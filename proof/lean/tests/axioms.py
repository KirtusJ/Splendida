"""Build disposable Lean projects to distinguish an admission from a broken job."""
import os
from pathlib import Path
import subprocess
import tempfile

DRIVER = Path(__file__).resolve().with_name("Axioms.lean")
GOOD = "theorem visible : True := True.intro"
CONTROLS = (
    ("control", GOOD, ""),
    ("spelling", "namespace Splendida.«_specAudit»\naxiom hidden : False\n"
                 "theorem concealed : False := hidden\nend Splendida.«_specAudit»", "hidden"),
    ("nested", "axiom nestedCheck : False", "nestedCheck"),
    ("admission", "theorem withheld : False := by sorry", "sorryAx"),
    ("native", "theorem computed : (37 : Nat) + 4 = 41 := by native_decide", "Lean.ofReduceBool"),
    ("ordinary", "axiom extraRoot : True", "extraRoot"),
)


def test():
    for case, content, expected in CONTROLS:
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            # elan resolves the active toolchain from the child working directory.
            (root / "lean-toolchain").write_bytes((DRIVER.parents[1] / "lean-toolchain").read_bytes())
            env = os.environ.copy()
            # Never import an existing Splendida.olean into the control.
            env["LEAN_PATH"] = str(root)

            def compile_source(key, body):
                base = root / key
                base.parent.mkdir(parents=True, exist_ok=True)
                source = base.with_suffix(".lean")
                source.write_text(body + "\n", encoding="utf-8")
                subprocess.run(["lean", "-o", base.with_suffix(".olean"), source],
                               cwd=root, env=env, check=True, timeout=60)
            compile_source("Splendida", GOOD)
            if case == "nested":
                compile_source("Splendida/Plain", "def clean := 0")
                compile_source("Splendida/Lower/Example", content)
            else:
                compile_source("Splendida/Example", content)
            p = subprocess.run(["lean", "--run", DRIVER], cwd=root, env=env,
                               capture_output=True, text=True, encoding="utf-8",
                               timeout=90)
            if (p.returncode != int(bool(expected)) or
                    (expected and ("unexpected axioms:" not in p.stderr or
                                   expected not in p.stderr))):
                raise RuntimeError((case, p.returncode, p.stdout, p.stderr))
            print(case, "refused" if expected else "accepted")


if __name__ == "__main__":
    test()
