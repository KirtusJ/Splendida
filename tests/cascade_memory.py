"""Compare two literal kernel routes on the same inputs, Windows x64 only."""
import ctypes as c
from ctypes import wintypes as w
from pathlib import Path
import shutil
import subprocess as sp
import sys
import time

class Counters(c.Structure):
    _fields_ = [("size", w.DWORD), ("faults", w.DWORD)] + [
        (n, c.c_size_t) for n in
        ("peak", "working", "paged_peak", "paged", "nonpaged_peak", "nonpaged", "pagefile", "pf_peak")]
class Available(c.Structure):
    _fields_ = [("size", w.DWORD), ("load", w.DWORD)] + [
        (n, c.c_uint64) for n in
        ("total", "free", "total_pf", "free_pf", "total_vm", "free_vm", "extra")]

def fn(dll,name,*args):
    f=getattr(c.WinDLL(dll,use_last_error=True),name)
    f.argtypes=args
    f.restype=w.BOOL
    return f
meminfo=fn("psapi","GetProcessMemoryInfo",w.HANDLE,c.POINTER(Counters),w.DWORD)
timer=fn("kernel32","GetProcessTimes",w.HANDLE,*([c.POINTER(c.c_uint64)]*4))
status=fn("kernel32","GlobalMemoryStatusEx",c.POINTER(Available))

def free():
    a=Available()
    a.size=c.sizeof(a)
    if not status(c.byref(a)):
        raise c.WinError(c.get_last_error())
    return a.free

def run(mode, program, files, proof, receipt):
    # Direct process only. Only one Lean session is active at a time.
    if free() < (6200 if mode == 'plain' else 2500) * 1024**2:
        raise RuntimeError('insufficient headroom')
    check=Counters()
    check.size=c.sizeof(check)
    command=[shutil.which('lean'),'-s','64000','--run',program]
    if mode=='plain':
        command.extend(['--','--direct'])
    command.extend(files)
    with sp.Popen(command,stdin=sp.PIPE,stdout=sp.PIPE,stderr=sp.PIPE) as proc:
        start=time.perf_counter()
        handle=int(proc._handle)
        last=free()
        peak=0
        data=proof
        while True:
            try:
                out,err=proc.communicate(input=data,timeout=.25)
                break
            except sp.TimeoutExpired:
                data=None
                if not meminfo(handle,c.byref(check),check.size):
                    proc.kill()
                    raise c.WinError(c.get_last_error())
                peak=max(peak,check.peak)
                last=min(last,free())
                if last<1152*1024**2 or time.perf_counter()-start>210:
                    proc.kill()
                    proc.communicate()
                    raise RuntimeError(('stopped for resource limit',last,peak))
        elapsed=time.perf_counter()-start
        if proc.returncode!=0 or out!=receipt or err:
            raise RuntimeError((mode,proc.returncode,err[:250],out[:250]))
        times=[c.c_uint64() for _ in range(4)]
        if not timer(handle,*(c.byref(q) for q in times)):
            raise c.WinError(c.get_last_error())
        if meminfo(handle,c.byref(check),check.size):
            peak=max(peak,check.peak)
        if not peak: raise ValueError('unmeasured')
        print(mode,len(out),f"{elapsed:.4f}",f"{times[3].value*1e-7:.4f}",f"{times[2].value*1e-7:.4f}",peak,last,flush=True)

def main():
    if len(sys.argv)<4:
        raise SystemExit("cascade_memory.py CASCADE_EXAMPLES EMPEROR_FRAMES plain split ...")
    x,p=map(Path,sys.argv[1:3])
    abi='windows'
    tables=[x/(a+'.ft01')for a in ('escape','clear','raised','spans')]
    image=p/(abi+'.bin')
    rep=p/(abi+'.sf01')
    proof=(x/'spans.fc01').read_bytes()
    pieces=[v.read_bytes()for v in tables]+[proof,image.read_bytes(),rep.read_bytes()]
    reply=b'VC01\x02'+b''.join(len(q).to_bytes(2,'little')for q in pieces)+b''.join(pieces)
    print("mode bytes wall_s user_s kernel_s peak_bytes minimum_sampled_free_bytes",flush=True)
    for mode in sys.argv[3:]:
        if mode not in ('plain','split'):raise ValueError('mode')
        run(mode,'CascadeReplay.lean',[*tables,abi,image,rep],proof,reply)
if __name__=='__main__':
    main()
