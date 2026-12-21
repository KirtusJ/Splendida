"""Compare the optional Lean replay with the standalone Rust test fixture."""
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parent.parent
want = (ROOT / "tests/data/members.reference").read_bytes()
reply = subprocess.run(["lake", "env", "lean", "-s", "64000", "--run", "tests/Index.lean"],
                       cwd=ROOT / "proof/lean", capture_output=True, timeout=120)
if len(want) != 550 or reply.returncode or reply.stdout != want or reply.stderr:
    raise RuntimeError((reply.returncode, len(reply.stdout), reply.stderr[:300]))
print("Matched the 38 policy bytes, 256 byte classes and 256 packed cells.")
