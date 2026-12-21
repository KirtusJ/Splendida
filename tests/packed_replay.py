"""Check the two bounded subprocess interfaces and optional Lean receipts."""

from argparse import ArgumentParser
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "proof" / "lean"
SAMPLES = ROOT / "examples"


def invoke(argv, data, status, reply=b"", cwd=ROOT):
    p = run(argv, cwd=cwd, input=data, capture_output=True, timeout=180)
    if p.returncode != status or (reply is not None and p.stdout != reply):
        raise ValueError((argv, status, p.returncode, p.stdout[:100], p.stderr[:120]))
    return p.stdout


def receipt(width, tag, image, ft, data):
    return (b"SK01" + bytes([width, tag, len(image)]) +
            len(ft).to_bytes(2, "little") + image + ft + data)


def main():
    parser = ArgumentParser()
    parser.add_argument("tool", type=Path)
    parser.add_argument("--kernel", action="store_true")
    args = parser.parse_args()
    tool = args.tool.resolve(strict=True)
    if args.kernel:
        run(["lake", "build", "Splendida.PackedProof"], cwd=LEAN, check=True, timeout=300)
    code = ["lake", "env", "lean", "-s", "64000", "--run", "PackedReplay.lean"]
    invoke([tool, "derive", "unknown"], b"", 3)
    invoke([tool, "check", "p32"], b"", 3)
    for mode, width in [("p32", 4), ("p64", 8)]:
        derive = [tool, "derive", mode]
        invoke(derive, (SAMPLES / "states" / "late.ft01").read_bytes(), 2)
        invoke(derive, b"FT01\0\xff\0\1", 0, (b"\x08\0\0\0" if width == 4 else
               b"\x40"+bytes(7))*256)
        invoke(derive, b"FT01\0\xff\0\1\0", 2)
        for name in ["blocks", "mail", "unicode"]:
            path = SAMPLES / "states" / (name+".ft01")
            policy = path.read_bytes()
            data = invoke(derive, policy, 0, None)
            if len(data) != width*256:
                raise ValueError("data length")
            for abi, tag in [("sysv", 1), ("windows", 2)]:
                leaf = SAMPLES / "packed" / (mode+"-"+abi+".bin")
                image = leaf.read_bytes()
                ok = [tool, "check", mode, abi, path, leaf]
                invoke(ok, data, 0)
                invoke(ok, data[:-1], 2)
                invoke(ok, data+b"x", 2)
                bad = bytearray(data)
                bad[0] ^= 1 if width == 4 else 8
                invoke(ok, bad, 1)
                with TemporaryDirectory() as temp:
                    changed = Path(temp) / "changed.bin"
                    for off in [0, len(image)//2, len(image)-1]:
                        corrupt = bytearray(image)
                        corrupt[off] ^= 1
                        changed.write_bytes(corrupt)
                        invoke(ok[:-1]+[changed], data, 2)
                    if args.kernel:
                        k = code+[mode, abi, path, leaf]
                        invoke(k, data, 0, receipt(width, tag, image, policy, data), LEAN)
                        if name == "mail":
                            invoke(k, bad, 1, cwd=LEAN)
                            invoke(k[:-1]+[changed], data, 1, cwd=LEAN)
            print(mode, name, len(data), "bytes", "kernel" if args.kernel else "standalone",
                  flush=True)


if __name__ == "__main__":
    main()
