"""Run after the optional Lean build in proof/lean. Requires a trusted checkout."""

from pathlib import Path
import struct
import subprocess
import time

root = Path(__file__).resolve().parents[1]
here = root / "proof" / "lean"
obs = root / "examples" / "observation"
fold = root / "examples" / "fold"


def test(mode, abi, table, image, cert, status, tag=None):
    args = ["lake", "env", "lean", "-s", "64000", "--run", "FoldReplay.lean"]
    if mode:
        args.append(mode)
    expected = b""
    if tag is not None:
        i, t = image.read_bytes(), table.read_bytes()
        code = {"sysv": 1, "windows": 2}[abi]
        header = tag + struct.pack("<BBHB", code, len(i), len(t), len(cert))
        expected = header + i + t + cert
    start = time.monotonic()
    out = subprocess.run(
        [*args, abi, table, image],
        input=cert, capture_output=True, cwd=here, timeout=180,
    )
    print(mode or "map", image.name, out.returncode, len(out.stdout),
          round(time.monotonic() - start, 3), flush=True)
    if out.returncode != status or out.stdout != expected:
        raise RuntimeError((status, tag, out.stdout[:40], out.stderr[:250]))


eq = (obs / "zeros.sc01").read_bytes()
pair = fold / "crlf.ft01"
lost = fold / "lost-carry-sysv.bin"
zeros = obs / "zeros.bin"
table = obs / "zeros.ft01"
word = b"SD01\x01\r\r\n"
test("witness", "sysv", pair, lost, word, 4, b"SX01")
test("counts", "windows", table, zeros, eq, 0, b"SQ01")
test(None, "sysv", pair, fold / "pair-sysv.bin",
     (fold / "pair-sysv.sf01").read_bytes(), 0, b"SR01")
test("witness", "sysv", pair, lost, word[:-1], 1)
test("witness", "sysv", pair, lost, word + b"\0", 1)
test("counts", "windows", table, zeros, eq[:-2] + b"\x02\0", 1)
test("counts", "sysv", pair, lost, word, 1)
test(None, "windows", table, zeros, eq, 1)
test("counts", "windows", obs / "epoch.ft01", obs / "epoch.bin",
     (obs / "epoch.sc01").read_bytes(), 2)
test("witness", "windows", obs / "nearby.ft01", obs / "epoch.bin",
     (obs / "nearby.sd01").read_bytes(), 2)
test("unknown", "sysv", pair, lost, word, 3)
