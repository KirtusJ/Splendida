"""Independent big-integer replay and process checks. No optional proof tools."""
from __future__ import annotations

import itertools
import math
from pathlib import Path
import random
import struct
import subprocess
import sys

EXAMPLES = Path(__file__).resolve().parents[1] / "examples" / "order"
FLAGS = {0: "PROVED", 1: "REJECTED", 2: "REFUTED", 3: "INCONCLUSIVE"}


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


# A polynomial is a map from a sorted tuple of variable names to an
# unbounded integer. No exponent packing, fixed workspace or machine words.
def collect(pairs):
    d = {}
    for k, v in pairs:
        d[k] = d.get(k, 0) + v
    return {k: v for k, v in d.items() if v}


def mul(a, b):
    return collect((tuple(sorted(i + j)), x * y)
                   for (i, x), (j, y) in itertools.product(a.items(), b.items()))


def plus(a, b, factor=1):
    return collect([*a.items(), *((k, v * factor) for k, v in b.items())])


def lit(v):
    return {(): v} if v else {}


def poly(expr, names):
    stack = []
    for tok in expr:
        if tok in {"+", "-", "*"}:
            b, a = stack.pop(), stack.pop()
            stack.append(mul(a, b) if tok == "*" else plus(a, b, 1 if tok == "+" else -1))
        else:
            stack.append({(tok,): 1} if tok in names else lit(int(tok)))
    require(len(stack) == 1, "postfix")
    return stack[0]


def holds(kind, p, point):
    value = sum(c * math.prod(point[name] for name in key) for key, c in p.items())
    return {"eq": value == 0, "ge": value >= 0, "gt": value > 0}[kind]


def oracle(s, e):
    """Semantic recheck of a *successful* within-format answer. Syntax is tested separately."""
    header, *rows, goal = (l.split() for l in s.decode("ascii").splitlines())
    names = header[2:]
    require(goal[0] == "goal" and len(set(names)) == len(names), "statement")
    kinds = [r[0] for r in rows]
    cond = [poly(r[1:], names) for r in rows]
    target = poly(goal[2:], names)
    tag, rest = e.split(b"\n", 1)
    require(rest.startswith(s) and e.endswith(b"\n"), "binding")
    at, *steps = [l.split() for l in rest[len(s):].decode("ascii").splitlines()]
    require(at[0] == "at" and len(at) == 1 + len(names), "point")
    incoming = dict(zip(names, map(int, at[1:])))
    require(all(holds(op, p, incoming) for op, p in zip(kinds, cond)), "premises")
    yes = holds(goal[1], target, incoming)
    if tag == b"SPX1":
        require(not steps and not yes, "counterexample")
        return 2
    require(tag == b"SPE1" and yes, "point disagreement")
    (scale, n), *lines = steps
    require(scale == "scale" and int(n) > 0, "scale")
    total = {}
    strict = False
    for rule, weight, *tail in lines:
        w = int(weight)
        if rule == "ideal":
            require(0 <= w < len(cond) and kinds[w] == "eq", "ideal")
            item = mul(cond[w], poly(tail, names))
        else:
            require(goal[1] != "eq" and w > 0, "positive coefficient")
            item = lit(w)
            if rule == "term":
                ids = list(map(int, tail))
                require(all(0 <= i < len(cond) for i in ids), "reference")
                strict |= all(kinds[i] == "gt" for i in ids)
                for i in ids:
                    item = mul(item, cond[i])
            else:
                require(rule in {"square", "weighted"}, "rule")
                if rule == "weighted":
                    i = int(tail.pop(0))
                    require(0 <= i < len(cond), "weighted")
                    item = mul(item, cond[i])
                root = poly(tail, names)
                item = mul(item, mul(root, root))
        total = plus(total, item)
    require(total == mul(lit(int(n)), target), "coefficient identity")
    require(goal[1] != "gt" or strict, "weak evidence for strict goal")
    return 0


def command(exe, args, data, code):
    r = subprocess.run([exe, *args], input=data, capture_output=True, timeout=20)
    require(r.returncode == code, (args, r.returncode, r.stderr[:150], r.stdout[-180:]))
    return r.stdout


def frame(jobs):
    return b"SPB1" + struct.pack("<I", len(jobs)) + b"".join(
        struct.pack("<II", len(s), len(e)) + s + e for s, e, _ in jobs)


def examples(exe):
    jobs = []
    for path in sorted(EXAMPLES.glob("*.spo1")):
        s = path.read_bytes()
        evidence, = [path.with_suffix(suffix) for suffix in [".spx1", ".spe1"]
                     if path.with_suffix(suffix).is_file()]
        e = evidence.read_bytes()
        rc = 0 if evidence.suffix == ".spe1" else 2
        require(oracle(s, e) == rc, path)
        jobs.append((s, e, rc))
        report = command(exe, ["check", path, evidence], b"", rc)
        require(s in report and FLAGS[rc].encode() in report, path)
        produced = command(exe, ["solve", "-"], s, rc)
        require(oracle(s, produced) == rc, path)
        rechecked = command(exe, ["check", path, "-"], produced, rc)
        require(FLAGS[rc].encode() in rechecked and s in rechecked, path)
        jobs.append((s, produced, rc))
    require(len(jobs) == 54, "incomplete catalogue")
    for name, ext, rc in [("coupled", "spe1", 0), ("edge-product", "spx1", 2)]:
        path = EXAMPLES / "limits" / (name + ".spo1")
        proof = path.with_suffix("." + ext)
        require(oracle(path.read_bytes(), proof.read_bytes()) == rc, name)
        command(exe, ["check", path, proof], b"", rc)
        # Future improvements may find the correct evidence, never the opposite.
        r = subprocess.run([exe, "solve", path], capture_output=True, timeout=12)
        if r.returncode == 3:
            require(not r.stdout, "partial answer")
        else:
            require(r.returncode == oracle(path.read_bytes(), r.stdout) == rc, name)
        print(name, "search", FLAGS[r.returncode], "supplied", FLAGS[rc])
    return jobs


def generated(rng):
    """Generate identities out of order and refute close alternatives."""
    for _ in range(512):
        a, b, c = (rng.randrange(1, 100) for _ in range(3))
        # (ax - by)^2 + cxy, all monomials scrambled independently.
        parts = [f"{a * a} x * x *", f"{b * b} y * y *", f"{c - 2*a*b} x * y *"]
        rng.shuffle(parts)
        domain = rng.choice(["R", "Z"])
        goal = f"{parts[0]} {parts[1]} + {parts[2]} +"
        s = f"SPO1 {domain} x y\nge x\nge y\ngoal ge {goal}\n".encode()
        proof = f"at 1 1\nscale 1\nsquare 1 {a} x * {b} y * -\nterm {c} 0 1\n".encode()
        e = b"SPE1\n" + s + proof
        yield s, e, 0
        bad = proof.replace(f"term {c} ".encode(), f"term {c+1} ".encode())
        yield s, b"SPE1\n" + s + bad, 1
        shifted = s[:-1] + b" 1 -\n"
        yield shifted, b"SPX1\n" + shifted + b"at 0 0\n", 2
        yield shifted, b"SPE1\n" + shifted + proof, 1


def differential(exe, base):
    rng = random.Random(711839)
    jobs = base + list(generated(rng))
    # Single-bit changes to the receiver binding, including header and final LF.
    for s, e, _ in base[::2]:
        for i in range(len(s)):
            k = 5 + i
            jobs.append((s, e[:k] + bytes([e[k] ^ (1 << (i % 8))]) + e[k+1:], 1))
        jobs.extend([(s, e[:-1], 1), (s, e+b"\n", 1), (s, e+b"\x00", 1)])
    s = b"SPO1 R x\ngoal ge x x *\n"
    overflow = (s, b"SPX1\n" + s + b"at 18446744073709551616\n", 3)
    jobs.extend([overflow] * 51)
    rng.shuffle(jobs)
    for st, proof, code in jobs:
        if code in (0, 2):
            require(oracle(st, proof) == code, st)
    packet = frame(jobs)
    first = command(exe, ["batch", "1"], packet, 1)
    lines = first.decode().splitlines()
    require(len(lines) == len(jobs), "batch length")
    for i, ((_, _, rc), line) in enumerate(zip(jobs, lines)):
        require(line.split()[:2] == [str(i), FLAGS[rc]], (i, rc, line))
    for n in (2, 3, 4, 7):
        require(command(exe, ["batch", str(n)], packet, 1) == first, "schedule dependence")
    for code in range(4):
        group = [j for j in jobs if j[2] == code][:3]
        command(exe, ["batch", "2"], frame(group), code)
    for bad in (packet[:7], frame([]), packet + b"x", packet[:-1],
                packet[:8] + b"\xff" * 4 + packet[12:]):
        require(not command(exe, ["batch", "2"], bad, 1), "partial batch")
    for k in ("0", "33", "-1"):
        require(not command(exe, ["batch", k], frame(base), 1), "worker cap")
    for query in [b"SPO1 R x\neq 2 x * 1 -\ngoal ge x\n",
                  b"SPO1 R x\ngt x\ngt 0 x -\ngoal gt x\n"]:
        require(not command(exe, ["solve", "-"], query, 3), "nonvacuity")
    print("batch rows", len(jobs), {v: sum(j[2] == k for j in jobs) for k, v in FLAGS.items()})
    print("1, 2, 3, 4, 7 workers agreed, including batch order and all rejections")


if __name__ == "__main__":
    tool = Path(sys.argv[1]).resolve()
    corpus = examples(tool)
    print("statements", len(corpus)//2, "supplied and independently produced evidence checked")
    differential(tool, corpus)
