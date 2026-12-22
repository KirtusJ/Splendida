"""Rebuild 18 fenced fixtures from the plain images and replay their claims."""
import argparse
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

LEAN = Path(__file__).resolve().parents[1]
EXAMPLES = LEAN.parents[1] / "examples"
POLICY = EXAMPLES / "states" / "mail.ft01"
LFENCE = bytes([15, 174, 232])
RUN = ["lake", "env", "lean", "-DwarningAsError=true", "-s", "64000", "--run"]


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def invoke(cmd, data=b"", status=0, output=b""):
    p = subprocess.run(cmd, input=data, cwd=LEAN, capture_output=True, timeout=180)
    if (p.returncode != status or (output is not None and output != p.stdout)
            or (not status and p.stderr)):
        raise RuntimeError((cmd, status, p.returncode, p.stdout[:96], p.stderr[:240]))
    return p.stdout


def relocate(raw, heads, jumps):
    """Move branch fields and targets separately, resolving signed old offsets."""
    def move(pos):
        # An existing jump to a load must land on the inserted fence.
        return pos + len(LFENCE) * sum(h < pos for h in heads)

    image = bytearray(raw)
    for head in reversed(heads):
        require(raw[head:head+3] == b"\x45\x0f\xb6", ("load", head))
        image[head:head] = LFENCE
    for field, width, dest in jumps:
        old = int.from_bytes(raw[field:field+width], "little", signed=True)
        require(field + width + old == dest, ("old branch", field, dest))
        start = move(field)
        delta = move(dest) - (start + width)
        image[start:start+width] = delta.to_bytes(width, "little", signed=True)

    # Mutants preserve the three fence bytes but move them behind the load,
    # or leave an old displacement so a back edge skips the new fence.
    bad = {"plain": raw, "truncated": image[:-1], "trailing": image+b"\0"}
    for i, head in enumerate(heads):
        start = move(head)
        end = start + len(LFENCE) + (4 if len(heads) == 1 else 5)
        bad[f"late{i}"] = image[:start] + image[start+3:end] + LFENCE + image[end:]
        bad[f"opcode{i}"] = image[:start] + b"\x90" + image[start+1:]
    for i, (field, width, _) in enumerate(jumps):
        start = move(field)
        bad[f"edge{i}"] = image[:start] + raw[field:field+width] + image[start+width:]
    return bytes(image), bad


def packed_fixture(mode, abi, entry):
    raw = (EXAMPLES / "packed" / f"{mode}-{abi}.bin").read_bytes()
    head = entry + 9
    return relocate(raw, [head], [(entry+5, 1, len(raw)-8), (len(raw)-15, 1, head)])


def grouped_fixture(abi, entry, k):
    raw = (EXAMPLES / "grouped" / f"{abi}-{k}.bin").read_bytes()
    head, tail, finish = entry + 14, len(raw) - 39, len(raw) - 14
    residue = tail - 4
    return relocate(raw, [head, tail], [
        (head-4, 4, residue), (residue-4, 4, head), (tail-1, 1, finish), (finish-1, 1, tail),
    ])


def check_images(path, image, mutants, data, receiver, emitter=None, verifier=None):
    path.write_bytes(image)
    invoke(receiver, data)
    if emitter:
        invoke(emitter, output=image)
        invoke(verifier, data)
    for bad in mutants.values():
        require(bad != image, "unchanged control")
        path.write_bytes(bad)
        invoke(receiver, data, 2)
        if verifier:
            invoke(verifier, data, 2)
    path.write_bytes(image)


def run(args, directory):
    policy = POLICY.read_bytes()
    rows = {mode: invoke([args.packed, "derive", mode], policy, output=None)
            for mode in ("p32", "p64")}
    for abi, tag, entry in [("sysv", 1, 11), ("windows", 2, 10)]:
        for mode, width in [("p32", 4), ("p64", 8)]:
            data = rows[mode]
            require(len(data) == width * 256, "wrong row count")
            image, bad = packed_fixture(mode, abi, entry)
            path = directory / f"{mode}f-{abi}.bin"
            layout = mode + "f"
            receiver = [args.packed, "check", layout, abi, POLICY, path]
            issuer = checker = None
            if args.emperor:
                issuer = [args.emperor[0], "emit", layout, abi]
                checker = [args.emperor[0], layout, abi, path]
            check_images(path, image, bad, data, receiver, issuer, checker)
            expected = (b"SK01" + bytes([width, tag, len(image)]) +
                        len(policy).to_bytes(2, "little") + image + policy + data)
            command = RUN + ["PackedReplay.lean", layout, abi, POLICY, path]
            invoke(command, data, output=expected)
            if abi == "sysv" and mode == "p32":
                for key in ("plain", "late0", "edge0", "edge1", "trailing"):
                    path.write_bytes(bad[key])
                    invoke(command, data, 2 if len(bad[key]) > 69 else 1)
                path.write_bytes(image)
                invoke(command, data[:-1], 2)
                invoke(command, bytes([data[0] ^ 1]) + data[1:], 1)
            if abi == "windows" and mode == "p64":
                # A P64F Windows image and a plain P32 Windows image are both 65 bytes.
                invoke(RUN + ["PackedReplay.lean", "p32", abi, POLICY, path], rows["p32"], 1)
                invoke(command, bytes([data[0] ^ 1]) + data[1:], 1)
                invoke(command[:-2] + [EXAMPLES / "states" / "blocks.ft01", path], data, 1)
        print(abi, "P32F and P64F receipts checked", flush=True)
        # Bind the transfer to the exact code from this ABI's preceding SK01.
        base = (directory / f"p64f-{abi}.bin").read_bytes()
        for k in range(2, 9):
            image, bad = grouped_fixture(abi, entry, k)
            path = directory / f"{abi}-{k}.bin"
            profile = ["--fenced", abi, str(k)]
            receiver = [args.grouped, *profile, POLICY, path]
            issuer = checker = None
            if args.emperor:
                issuer = [args.emperor[1], "emit", *profile]
                checker = [args.emperor[1], "check", *profile, path]
            check_images(path, image, bad, rows["p64"], receiver, issuer, checker)
            expected = b"GX01" + bytes([tag, k, len(base), len(image)]) + base + image
            # Stop Lean's own option parser before the driver's --fenced flag.
            command = RUN + ["GroupReplay.lean", "--", *profile]
            invoke(command, image, output=expected)
            if abi == "sysv" and k == 8:
                for key in ("plain", "late0", "late1", "edge0", "edge1", "edge2", "edge3", "trailing"):
                    invoke(command, bad[key], 2 if len(bad[key]) > 234 else 1)
                invoke(command[:-1] + ["7"], image, 1)
                invoke(command[:-2] + ["windows", "8"], image, 1)
                invoke(command[:-1] + ["08"], image, 3)
            if abi == "windows" and k == 2:
                invoke(RUN + ["GroupReplay.lean", abi, str(k)], image, 1)
        print(abi, "GB01F transfers checked for widths 2 through 8", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packed", type=Path)
    parser.add_argument("grouped", type=Path)
    parser.add_argument("--emperor", type=Path, nargs=2, metavar=("PACKED", "GROUPED"),
                        help="compare Emperor's emitted bytes and structural verdicts too")
    args = parser.parse_args()
    args.packed = args.packed.resolve(strict=True)
    args.grouped = args.grouped.resolve(strict=True)
    if args.emperor:
        args.emperor = [exe.resolve(strict=True) for exe in args.emperor]
    with TemporaryDirectory() as tmp:
        run(args, Path(tmp))


if __name__ == "__main__":
    main()
