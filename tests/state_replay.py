"""Standalone certificate replay and optional literal Lean checks."""

from argparse import ArgumentParser
from json import dumps
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory


ROOT=Path(__file__).resolve().parents[1]
FIX=ROOT / "examples" / "states"
LEAN=ROOT / "proof" / "lean"


def call(cmd, data, code, output=b"", cwd=ROOT):
    p=run(cmd,input=data,capture_output=True,cwd=cwd,timeout=180)
    if p.returncode!=code or p.stdout!=output:
        raise ValueError((cmd,p.returncode,code,p.stdout[:100],p.stderr[:100]))


def report(lower,upper,exact):
    obj=dict(verified_lower_bound=lower,policy_upper_bound=upper,exact_minimum=exact)
    return (dumps(obj,separators=(",",":"))+"\n").encode("ascii")


def delayed(tool):
    table=FIX/"late.ft01"
    cert=(FIX/"late.sl01").read_bytes()
    source=(LEAN/"Splendida"/"LateCut.lean").read_text(encoding="utf8")
    literal=source.split("def literal : Bytes :=",1)[1].split("[",1)[1].split("]",1)[0]
    if bytes(int(x) for x in literal.split(","))!=table.read_bytes():
        raise ValueError("the late table differs from the Lean literal")
    call([tool,"prove",table],b"",0,cert)
    call([tool,"check",table,"1"],cert,0)
    call([tool,"explain",table,"1"],cert,0,report(1,10,None))
    call([tool,"exact",table,"1"],cert,1)
    call([tool,"exact",table,"2"],cert,1)
    call([tool,"explain",table,"2"],cert,1)


def trial(tool,name,bound,kernel,tmp):
    table=FIX/(name+".ft01")
    t=table.read_bytes()
    cert=(FIX/(name+".sl01")).read_bytes()
    goal=str(bound)
    call([tool,"prove",table],b"",0,cert)
    checker=[tool,"check",table,goal]
    call(checker,cert,0)
    call([tool,"exact",table,goal],cert,0)
    call([tool,"exact",table,"1"],cert,1)
    call([tool,"exact",table,goal],cert[:-1],2)
    call([tool,"explain",table,"1"],cert,0,report(bound,bound,bound))
    call([tool,"explain",table,goal],cert,0,report(bound,bound,bound))
    call([tool,"explain",table,goal],cert[:-1],2)
    call([tool,"explain",table],cert,3)
    call(checker,b"SL01\x01\x00\x00",1)
    call([tool,"check",table,str(bound+1)],cert,1)
    call([tool,"check",table,"0"+goal],cert,3)
    call([tool,"check",table,"0"],cert,3)
    call([tool,"check",table,"17"],cert,3)
    call(checker,cert[:-1],2)
    call(checker,cert+b"\0",2)
    call(checker,cert.ljust(519,b"\0"),2)
    d=cert[5]
    collision=cert[:7+d]+cert[7:7+d]+cert[7+2*d:]
    call(checker,collision,1)
    changed=tmp/"changed.ft01"
    changed.write_bytes(b"FT01"+t[4:5]+b"\xff\0\0"*(1+t[4]))
    call([tool,"check",changed,goal],cert,1)
    call([tool,"made-up",table],b"",3)
    print(name,bound,"states",len(cert),"proof bytes",flush=True)
    if not kernel:
        return
    cmd=["lake","env","lean","-s","64000","--run","StateReplay.lean"]
    want=b"SN01"+bytes([bound])+len(t).to_bytes(2,"little")+len(cert).to_bytes(2,"little")+t+cert
    call(cmd+[table,goal],cert,0,want,LEAN)
    call(cmd+[table,goal],collision,1,cwd=LEAN)
    call(cmd+[table,str(bound+1)],cert,1,cwd=LEAN)
    call(cmd+[changed,goal],cert,1,cwd=LEAN)
    print(name,"kernel",len(want),"receipt bytes",flush=True)


if __name__=="__main__":
    parser=ArgumentParser()
    parser.add_argument("tool",type=Path)
    parser.add_argument("--kernel",action="store_true")
    args=parser.parse_args()
    binary=args.tool.resolve(strict=True)
    if args.kernel:
        run(["lake","build","Splendida.StateEvidence","Splendida.LateCut"],cwd=LEAN,check=True,timeout=300)
    delayed(binary)
    with TemporaryDirectory() as d:
        for nm,goal in [("blocks",4),("mail",6),("unicode",8)]:
            trial(binary,nm,goal,args.kernel,Path(d))
