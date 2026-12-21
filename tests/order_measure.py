"""Measure complete batch processes. Write CSV to stdout, diagnostics to stderr."""
import csv
from pathlib import Path
import random
import statistics
import subprocess
import sys
from time import perf_counter_ns

sys.path.insert(0, str(Path(__file__).parent.resolve()))
from order_replay import EXAMPLES, FLAGS, frame, require  # noqa: E402


def records():
    jobs = []
    for s in sorted(EXAMPLES.glob("*.spo1")):
        p = s.with_suffix(".spe1")
        if p.exists():
            jobs.append((s.read_bytes(), p.read_bytes(), 0))
    return jobs


def measure(exe, payload, workers, rows):
    start = perf_counter_ns()
    r = subprocess.run([exe, "batch", str(workers)], input=payload,
                       stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=30)
    elapsed = perf_counter_ns() - start
    require(not r.returncode and not r.stderr, "unexpected exit")
    result = r.stdout.splitlines()
    require(len(result) == rows, "cardinality")
    for i, line in enumerate(result):
        require(line.startswith(f"{i} {FLAGS[0]} ".encode()), "outcome")
    return elapsed, r.stdout


def main(exe):
    csvout = csv.writer(sys.stdout, lineterminator="\n")
    csvout.writerow(["rows", "packet_bytes", "round", "place", "workers", "elapsed_ns"])
    jobs = records()
    require(len(jobs) == 20, "pinned workload")
    rng = random.Random(671)
    for repeat in (1, 64, 640):
        batch = jobs * repeat
        n = len(batch)
        wire = frame(batch)
        timings = {1: [], 2: [], 4: []}
        _, reference = measure(exe, wire, 1, n)
        for block in range(9):
            order = list(timings)
            rng.shuffle(order)
            for place, workers in enumerate(order):
                elapsed, result = measure(exe, wire, workers, n)
                require(result == reference, "cross-worker mismatch")
                csvout.writerow((n, len(wire), block, place, workers, elapsed))
                timings[workers].append(elapsed)
        for workers, times in timings.items():
            paired = [a / b for a, b in zip(timings[1], times)]
            print(f"{n} rows, {workers} workers: median {statistics.median(times)/1e6:.3f} ms,"
                  f" median paired ratio {statistics.median(paired):.3f},"
                  f" range {min(paired):.3f}..{max(paired):.3f}", file=sys.stderr)


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
