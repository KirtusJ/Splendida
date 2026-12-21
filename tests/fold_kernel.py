"""Optional kernel replay of immutable local fixtures. Lean 4.19.0."""
from pathlib import Path
import re
import struct
import subprocess
import tempfile

BASE = Path(__file__).resolve().parents[1]
EXAMPLES = BASE / "examples/fold"
CMD = ["lake", "env", "lean", "-s", "64000", "--run", "FoldReplay.lean"]


def replay(abi, table, program, proof, expect):
    p = subprocess.run([*CMD, abi, table, program], cwd=BASE / "proof/lean",
                       input=proof, capture_output=True, timeout=90)
    expected = b""
    if expect == 0:
        a, t = program.read_bytes(), table.read_bytes()
        expected = (b"SR01" + struct.pack("<BBHB", {"sysv": 1, "windows": 2}[abi],
                                         len(a), len(t), len(proof)) + a + t + proof)
    if (p.returncode, p.stdout, p.stderr) != (expect, expected, b""):
        raise RuntimeError(program.name, abi, expect, p.returncode,
                           p.stdout[:120], p.stderr[:800])
    print(program.name, abi, "status", p.returncode, "reply", len(p.stdout), flush=True)


def main():
    t = EXAMPLES / "crlf.ft01"
    # The named application theorem refers to this literal policy.
    src = (BASE/"proof/lean/Splendida/LinePairs.lean").read_text(encoding="utf-8")
    values, = re.findall(r"^def policy : Bytes := \[(.*)\]$", src, re.M)
    if t.read_bytes() != bytes(int(x, 16) for x in values.split(",")):
        raise RuntimeError("the named Lean policy no longer matches the FT01 file")
    for abi in ("windows", "sysv"):
        pair = EXAMPLES / ("pair-"+abi+".bin")
        mask = EXAMPLES / ("mask-"+abi+".bin")
        m = pair.with_suffix(".sf01").read_bytes()
        replay(abi, t, pair, m, 0)
        replay(abi, t, mask, mask.with_suffix(".sf01").read_bytes(), 0)
        replay(abi, t, EXAMPLES / ("lost-carry-"+abi+".bin"), m, 1)
    replay("windows", t, pair, m, 1)
    replay("sysv", t, mask, m, 1)
    replay("sysv", t, pair, m+b"\x00", 1)
    replay("sysv", t, pair, m*3, 2)
    with tempfile.TemporaryDirectory() as d:
        bad = Path(d) / "policy.ft01"
        bad.write_bytes(t.read_bytes()[:-1])
        replay("sysv", bad, pair, m, 1)
        bad.write_bytes(b"FT01\x10")
        replay("sysv", bad, pair, m, 2)
        bad.write_bytes(b"FT01\x00"+b"\xff"*1020)
        replay("sysv", bad, pair, m, 2)


if __name__ == "__main__":
    main()
