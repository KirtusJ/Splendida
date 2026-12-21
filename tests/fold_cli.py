"""Process boundary checks for the SF01 receiver. No received code is run."""
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1] / "examples/fold"


def run(cmd, data=b"", status=0, reply=b""):
    p = subprocess.run(cmd, input=data, capture_output=True, timeout=10)
    if (p.returncode, p.stdout) != (status, reply) or (status == 0 and p.stderr):
        raise RuntimeError(cmd, p.returncode, p.stdout, p.stderr)
    return p.stderr


def test(exe):
    table = ROOT / "crlf.ft01"
    for abi in ("windows", "sysv"):
        for variant in ("pair", "mask"):
            base = ROOT / f"{variant}-{abi}"
            args = [abi, table, base.with_suffix(".bin")]
            answer = base.with_suffix(".sf01").read_bytes()
            run([exe, "prove", *args], reply=answer)
            check = [exe, "check", *args]
            run(check, answer)
            for invalid in (answer[:-1], answer + b"\x00", answer * 33, b"", b"SF01"):
                run(check, invalid, 2)
            run([*check, "extra"], answer, 3)
            other = ROOT / f"{'mask' if variant == 'pair' else 'pair'}-{abi}.sf01"
            run(check, other.read_bytes(), 1)
        bad = [abi, table, ROOT / f"lost-carry-{abi}.bin"]
        for mode, data in (("prove", b""), ("check", (ROOT / f"pair-{abi}.sf01").read_bytes())):
            reason = run([exe, mode, *bad], data, 1)
            if b"state: 1, byte: 13," not in reason:
                raise RuntimeError(reason)
    print("SF01 process checks passed for both ABIs, two maps and the carry defect")


if __name__ == "__main__":
    test(sys.argv[1])
