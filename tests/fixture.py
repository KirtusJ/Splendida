"""Independent process-level cases for the SP01 interface, without generating source."""
import argparse
import csv
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parent


def rows(name):
    with (ROOT / name).open(encoding="ascii", newline="") as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def require(ok, case):
    if not ok:
        raise ValueError(case)


def test(executable=None, kernel=False):
    files = {}
    good = {}
    seen = set()
    if kernel:
        command = ["lake", "env", "lean", "--run", "Replay.lean"]
    else:
        command = [str(executable.resolve(strict=True))]

    def check(data, status, reply, label):
        p = subprocess.run(command, input=data, capture_output=True, timeout=60,
                           cwd=(ROOT.parent / "proof/lean") if kernel else ROOT)
        if kernel and status:
            require(p.returncode == status
                    and not p.stdout and not p.stderr, (label, p))
        else:
            require((p.returncode, p.stdout, p.stderr) == (status, reply, b""), (label, p))
        return p.stdout

    cases = rows("cases.tsv")
    for row in cases:
        label = row["case"]
        data = b"SP01" + int(row["limit"]).to_bytes(4, "little") + bytes.fromhex(row["hex"])
        require(label not in files and data not in seen, label)
        files[label] = data
        seen.add(data)
        if row["verdict"] == "accept":
            good[label] = check(data, 0, data, label)
        elif row["verdict"] == "mismatch":
            reply = int(row["x"]).to_bytes(4, "little") + bytes([int(row["actual"]), int(row["expected"])])
            check(data, 1, reply, label)
        else:
            require(row["verdict"] == "outside", label)
            check(data, 2, b"", label)
    require(files["borrow"] == (ROOT.parent / "examples/ten.sp01").read_bytes(), "example")
    probes = rows("replay.tsv")
    for row in probes:
        require((good[row["source"]] == files[row["target"]]) == (row["expected"] == "accept"), row)
    special = b"\x00\x0a\x0d\x1a"
    transport = b"SP01" + special + bytes.fromhex("31 c0 81 ff") + special + bytes.fromhex("0f 96 c0 c3")
    check(transport, 0, transport, "binary pipe")
    p = subprocess.run([*command, "unexpected"], input=transport, capture_output=True, timeout=60,
                       cwd=(ROOT.parent / "proof/lean") if kernel else ROOT)
    require((p.returncode, p.stdout) == (3, b""), "unexpected argument is a usage error")
    for data in [b"", b"SP02"+files["borrow"][4:], files["borrow"][:8]+b"\0"*10,
                 transport+b"\0", files["borrow"]+files["borrow"]]:
        check(data, 2, b"", "framing")
    print("kernel" if kernel else command[0], len(cases), "cases,", len(probes),
          "reply comparisons, 6 framing controls")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--exe", type=Path)
    mode.add_argument("--kernel", action="store_true")
    options = parser.parse_args()
    test(options.exe, options.kernel)
