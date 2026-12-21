"""Binary CLI controls, independent of any native code."""
import subprocess
from pathlib import Path
import sys
import tempfile

# Source has three states. Outside strings only ':' emits. Quotes toggle,
# backslash inside escapes the next byte. No syntax validity is checked.
DATA = bytes.fromhex("46 54 30 31 02 21 00 00 22 01 00 39 00 00 3A 00 01 "
                     "FF 00 00 21 01 00 22 00 00 5B 01 00 5C 02 00 FF 01 00 FF 01 00")


def test(exe):
    with tempfile.TemporaryDirectory() as d:
        file = Path(d) / "sample.ft01"

        def check(action, data=b"", code=0, result=b""):
            run = subprocess.run([exe, action, file], input=data, capture_output=True, timeout=20)
            if (run.returncode != code or run.stdout != result or
                    (code == 1 and b"Pair" not in run.stderr)):
                raise ValueError(run)
        file.write_bytes(DATA)
        first = bytes((34, 58, 92))
        check("protect", result=first)
        check("contract", first)
        check("contract", bytes(range(256)))
        for i in range(len(first)):
            check("contract", first[:i] + first[i + 1:], 1)
        for data in (first[::-1], first + b"\\", bytes(257)):
            check("contract", data, 2)
        file.write_bytes(DATA + b"\0")
        check("protect", code=2)
        check("contract", first, 2)
        for event in [0, 1]:
            file.write_bytes(b"FT01\0\xff\0" + bytes([event]))
            marks = bytes(range(256)) if event else b""
            check("protect", result=marks)
            check("contract", marks)
        print("15 generation and receiver cases")


if __name__ == "__main__":
    test(Path(sys.argv[1]).resolve())
