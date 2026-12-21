"""Exercise the grouped receiver without executing an instruction file."""

from argparse import ArgumentParser
from pathlib import Path
import subprocess as sp
import tempfile

BASE = Path(__file__).resolve().parents[1]
G = BASE / "examples/grouped"
P = BASE / "examples/packed"
T = BASE / "examples/states"
LEAN = BASE / "proof/lean"


def need(ok, why):
    if not ok:
        raise ValueError(why)


def run(cmd, data, status=0, out=b"", cwd=BASE):
    p = sp.run(cmd, cwd=cwd, input=data, capture_output=True, timeout=35)
    need(p.returncode == status and p.stdout == out and (status or not p.stderr),
         (cmd, p.returncode, p.stderr[:180], p.stdout[:80]))


def kernel(abi, k, raw, rc=0):
    old = (P/f"p64-{abi}.bin").read_bytes() if rc == 0 else None
    if old:
        tag = 1 if abi == "sysv" else 2
        out = b"GX01" + bytes([tag, k, len(old), len(raw)]) + old + raw
    else:
        out = b""
    run(["lake", "env", "lean", "-s", "64000", "--run", "GroupReplay.lean",
         abi, str(k)], raw, rc, out, LEAN)


def main():
    ap = ArgumentParser()
    ap.add_argument("receiver", type=Path)
    ap.add_argument("--kernel", action="store_true")
    opts = ap.parse_args()
    tool = opts.receiver.resolve(strict=True)
    with tempfile.TemporaryDirectory() as d:
        table, bad = Path(d)/"zero.ft01", Path(d)/"other.bin"
        table.write_bytes(b"FT01\x00\xff\x00\x00")
        data = bytes(2048)
        for abi in ("sysv", "windows"):
            for k in range(2, 9):
                image = G / f"{abi}-{k}.bin"
                raw = image.read_bytes()
                run([tool, abi, str(k), table, image], data)
                run([tool, abi, str(2 if k == 8 else k+1), table, image], data, 2)
                if opts.kernel:
                    kernel(abi, k, raw)
        image = G / "windows-8.bin"
        raw = image.read_bytes()
        cmd = [tool, "windows", "8", table, image]
        run(cmd, data[1:], 2)
        run(cmd, data+b"\x00", 2)
        run(cmd, data[:-1]+b"\x08", 2)
        run(cmd, b"\x40"+data[1:], 2)
        run(cmd, b"\x01"+data[1:], 2)
        run(cmd[:3]+[T/"unicode.ft01", image], data, 2)
        run(cmd[:1]+["win"]+cmd[2:], data, 3)
        for arg in ["0", "1", "9", "08", "+8", "-1", "4.0"]:
            run(cmd[:2]+[arg]+cmd[3:], data, 3)
        for b in [raw[:-1], raw+b"xx", raw[:-1]+b"\x00", bytes(2048)]:
            bad.write_bytes(b)
            run(cmd[:-1]+[bad], data, 2)
        if opts.kernel:
            kernel("sysv", 8, raw, 1)
            kernel("windows", 7, raw, 1)
            kernel("windows", 8, raw[:-1]+b"\x00", 1)
            kernel("windows", 8, raw+b"\x00\x00", 2)
            kernel("windows", "08", raw, 3)
            kernel("foo", 7, b"", 3)
    print("14 grouped images and adverse cases checked", "kernel" if opts.kernel else "standalone")


if __name__ == "__main__":
    main()
