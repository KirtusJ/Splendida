"""Exercise the dedicated count receiver and its proof/disproof exit codes."""
from pathlib import Path
from subprocess import run
import sys

exe = Path(sys.argv[1]).resolve(strict=True)
root = Path(__file__).resolve().parents[1] / "examples"
obs = root / "observation"
phase = root / "fold"
total = 0


def expect(status, cmd, proof=b"", out=b""):
    global total
    res = run([exe, *cmd], input=proof, capture_output=True, timeout=15)
    if res.returncode != status or out != res.stdout:
        raise RuntimeError((cmd, status, res.returncode, res.stderr[:128], res.stdout[:128]))
    total += 1


for leaf, table, proof, rc in (
    ("zeros", "zeros", "zeros.sc01", 0),
    ("epoch", "epoch", "epoch.sc01", 0),
    ("epoch", "nearby", "nearby.sd01", 4),
):
    args = ["windows", obs / (table + ".ft01"), obs / (leaf + ".bin")]
    data = (obs / proof).read_bytes()
    expect(rc, ["compare", *args], out=data)
    expect(rc, ["check", *args], data)
    expect(2, ["check", *args], b"SF01\x02\0\0")
    expect(2, ["check", *args], data[:4])
    expect(2, ["check", *args], data + b"\0")
    expect(2, ["check", *args], data[:4] + b"\1" + data[5:])
    expect(2, ["check", *args], bytes(1033))
    expect(3, ["prove", *args])

a = ["sysv", phase / "crlf.ft01", phase / "lost-carry-sysv.bin"]
word = b"SD01\x01\r\r\n"
expect(4, ["compare", *a], out=word)
expect(4, ["check", *a], word)
expect(1, ["check", *a], word + b"\r")
expect(1, ["check", *a], word[:-1])
expect(2, ["compare", "windows", *a[1:]])
expect(3, ["compare", *a, "extra"])
expect(3, ["compare", "sysv", obs, a[2]])
expect(3, [])
print(f"observations: {total} process checks")
