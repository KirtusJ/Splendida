"""Exercise the first-fault property on a fixed syntax-admitted image."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parents[1]


def test(tool):
    sample = HERE / "examples/fold"
    pair = sample / "pair-windows.bin"
    frames = (sample / "pair-windows.sf01").read_bytes()
    policy = sample / "crlf.ft01"

    def check(args, data, status, evidence=b""):
        p = subprocess.run([tool, *args], input=data, capture_output=True, timeout=10)
        if p.returncode != status or p.stdout or evidence not in p.stderr:
            raise RuntimeError((args, p.returncode, p.stdout[:128], p.stderr[:128]))
    check(["check","windows",policy,pair], frames, 0)
    for mode, status, evidence in (("0",1,b"Mismatch"), ("1",1,b"Mismatch"),
                                    ("2",2,b"State"), ("01",3,b""), ("+1",3,b""),
                                    ("-1",3,b""), ("256",3,b"")):
        check(["check-fault",mode,"windows",policy,pair],frames,status,evidence)

    # The wrong ABI must be refused before checking the additional law.
    check(["check-fault","1","sysv",policy,pair],frames,2,b"SF01")
    if hasattr(os, "mkfifo"):
        with tempfile.TemporaryDirectory() as d:
            path=Path(d)/"pipe"
            os.mkfifo(path)
            check(["check","windows",path,pair],frames,3)
            check(["check","windows",policy,path],frames,3)
            check(["check-fault","0","windows",path,pair],frames,3)
    print("first-fault request and refusal controls passed")


if __name__=="__main__":
    test(Path(sys.argv[1]).resolve(strict=True))
