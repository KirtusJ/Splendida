"""Reconstruct pairs of actual literal claims. No submitted image is executed."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import sys
import time

LEAN = Path(__file__).resolve().parents[1] / "proof" / "lean"


def frame_record(root, folder, abi):
    items = [root / (p+".ft01") for p in ("escape", "clear", "raised")]
    items += [folder / p for p in ("spans.ft01", "spans.fc01", abi+".bin", abi+".sf01")]
    parts = [p.read_bytes() for p in items]
    lengths = b"".join(len(x).to_bytes(2, "little") for x in parts)
    return b"VC01" + bytes([{"sysv": 1, "windows": 2}[abi]]) + lengths + b"".join(parts)


def replay(folder, x, y, status):
    a, b = folder / "a.vc", folder / "b.vc"
    a.write_bytes(x)
    b.write_bytes(y)
    args = ["lake", "env", "lean", "-s", "64000", "--run", "MigrationReplay.lean", a, b]
    start = time.monotonic()
    p = run(args, capture_output=True, cwd=LEAN, timeout=390)
    want = b"VH01"+x+y if status == 0 else b""
    if p.returncode != status or p.stdout != want or p.stderr:
        raise RuntimeError((status, p.returncode, p.stdout[:80], p.stderr[:300]))
    if status == 0:
        print("verified", len(want), "bytes in", round(time.monotonic()-start, 2), "s", flush=True)


def test(root, folder):
    x = frame_record(root, root, "sysv")
    y = frame_record(root, root/"detail", "windows")
    for z in (b"", x[:18], x[:-1], x+b"x", b"VH01"+x[4:], x[:4]+b"\0"+x[5:],
              x[:5]+b"\xff\xff"+x[7:], b"x"*4395):
        replay(folder, z, y, 2)
    for z in (x[:4]+b"\2"+x[5:], x[:26]+bytes([x[26]^1])+x[27:],
              x[:-1]+bytes([x[-1]^1])):
        replay(folder, z, y, 1)
    print("eleven negative requests refused before publication", flush=True)
    replay(folder, x, y, 0)
    replay(folder, frame_record(root, root, "windows"),
           frame_record(root, root/"detail", "sysv"), 0)


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("migration_replay.py EMPEROR_FRAME_DIRECTORY")
    with TemporaryDirectory() as tmp:
        test(Path(sys.argv[1]).resolve(strict=True), Path(tmp))
