"""File, process and optional Lean checks. This script never runs a submitted image."""
from argparse import ArgumentParser
from pathlib import Path
import struct
from subprocess import run
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "proof" / "lean"
DIR = ROOT / "examples" / "cascade"
TABLES = [DIR / (name+".ft01") for name in ("escape", "clear", "raised", "spans")]
W = (DIR / "spans.fc01").read_bytes()
KERNEL = ["lake", "env", "lean", "-s", "64000", "--run", "CascadeReplay.lean"]


def expect(cmd, raw=b"", expected=b"", status=0, cwd=ROOT):
    res = run(cmd, input=raw, capture_output=True, cwd=cwd, timeout=240)
    if res.returncode != status or res.stdout != expected:
        raise RuntimeError((cmd, res.returncode, res.stderr[:250], res.stdout[:60]))


def readback(names, proof, tag=0, images=()):
    blocks = [x.read_bytes() for x in names]+[proof]
    blocks.extend([x.read_bytes() for x in images] if images else (b"", b""))
    return (b"VC01"+bytes([tag])+struct.pack("<7H", *map(len, blocks))+b"".join(blocks))


def machine(args, scratch):
    tool = args.receiver.resolve(strict=True)
    basic = [tool, "check", *TABLES]
    a, b, c, target = TABLES
    expect([tool, "table", a, b, c], expected=target.read_bytes())
    expect([tool, "prove", a, b, c], expected=W)
    expect(basic, W)
    expect([tool, "check", a, c, b, target], W, status=1)
    expect([tool, "check", a, a, c, target], W, status=2)
    expect([tool, "check", a, b, c], W, status=3)
    expect([tool, "table", a, b, c, target], status=3)
    expect([tool, "table", a, b, scratch], status=3)
    expect(basic, W[:-1], status=2)
    expect(basic, W+b"x", status=2)
    expect(basic, b"SQ01"+W[4:], status=2)
    expect(basic, b"\0"*264, status=2)
    # The equality receipt is a different artifact, even if an author
    # chooses the correct header size for a putative map.
    if args.observe:
        folder = ROOT / "examples" / "observation"
        typ = folder / "zeros.ft01"
        img = folder / "zeros.bin"
        observe = [args.observe.resolve(strict=True), "check", "windows", typ, img]
        eq = (folder / "zeros.sc01").read_bytes()
        expect([observe[0], "compare", *observe[2:]], expected=eq)
        expect(observe, eq)
        expect(observe, W, status=2)
        q = (b"SQ01" + struct.pack("<BBHB", 2, img.stat().st_size, typ.stat().st_size, len(eq))
             + img.read_bytes()+typ.read_bytes()+eq)
        expect(basic, q, status=2)
    # One chain requires all 256 product rows and the last refinement.
    left = scratch / "left.ft01"
    right = scratch / "right.ft01"
    left.write_bytes(b"FT01\0\xff\x00\x00")
    chain = b"FT01\xff"+b"".join(bytes((255, min(255, i+1), int(i == 255))) for i in range(256))
    right.write_bytes(chain)
    part = [left, right, right]
    proof = b"FC01\0\xff\xff"+bytes(range(256))
    expect([tool, "table", *part], expected=chain)
    expect([tool, "prove", *part], expected=proof)
    expect([tool, "check", *part, right], proof)
    expect([tool, "prove", a, right, right], status=2)
    right.write_bytes(chain+b"x"*196613)
    expect([tool, "table", *part], status=2)
    print("standalone cascade, incompatible inputs and 256-class chain passed", flush=True)


def kernel(frames):
    expect(KERNEL+TABLES, W, readback(TABLES, W), cwd=LEAN)
    for cert in (b"SQ01"+W[4:], W[:-1], W+b"\0", W[:-1]+b"\x08"):
        expect(KERNEL+TABLES, cert, status=1, cwd=LEAN)
    expect(KERNEL+TABLES, b"\0"*24, status=2, cwd=LEAN)
    expect(KERNEL+TABLES+["abi", "image", "map"], W, status=3, cwd=LEAN)
    print("standalone literal receipt and negative inputs passed", flush=True)
    if not frames:
        return
    for tag, abi in enumerate(("sysv", "windows"), 1):
        pair = [frames/(abi+ext) for ext in (".bin", ".sf01")]
        if TABLES[-1].read_bytes() != (frames/"spans.ft01").read_bytes():
            raise ValueError("different intermediate table")
        expect(KERNEL+TABLES+[abi, *pair], W, readback(TABLES, W, tag, pair), cwd=LEAN)
        wrong = "windows" if tag == 1 else "sysv"
        expect(KERNEL+TABLES+[wrong, *pair], W, status=1, cwd=LEAN)
        print(abi, "joined literal receipt and alternate ABI refusal", flush=True)


if __name__ == "__main__":
    ap = ArgumentParser()
    ap.add_argument("receiver", type=Path)
    ap.add_argument("--observe", type=Path)
    ap.add_argument("--kernel", action="store_true")
    ap.add_argument("--frames", type=Path, help="Emperor frames directory for the joined Lean replay")
    args = ap.parse_args()
    if args.frames and not args.kernel:
        ap.error("--frames needs --kernel")
    with TemporaryDirectory() as tmp:
        machine(args, Path(tmp))
    if args.kernel:
        kernel(args.frames.resolve(strict=True) if args.frames else None)
