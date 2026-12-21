"""Local literal replay fixtures. Trusted source and toolchain, no byte execution."""
from pathlib import Path
import subprocess
import sys

LEAN = Path(__file__).resolve().parents[1] / "proof" / "lean"
SYS, WIN = 0, 1
OUT = bytes(7)
PASS = b"\x02" + bytes(6)
BODY = bytes.fromhex("83 ff 0b 19 c0 f7 d8 c3")
OTHER = bytes.fromhex("83 f9 0b 19 c0 f7 d8 c3")


def need(x, why):
    if not x:
        raise ValueError(why)


def word(x):
    need(type(x) is int and 0 <= x < 1 << 32, "unsigned word")
    return x.to_bytes(4, "little")


def port(found):
    need(type(found) is int and found in (SYS, WIN), "argument")
    return bytes([1, found]) + bytes(5)


def mismatch(x, actual, expected):
    need(type(actual) is bool and type(expected) is bool, "Boolean")
    return b"\x03" + word(x) + bytes([actual, expected])


def record(arg, limit, body, answer):
    need(type(arg) is int and arg in (SYS, WIN), "argument")
    need(type(body) is bytes and len(body) <= 32, "body")
    need(type(answer) is bytes and len(answer) == 7, "verdict")
    return bytes([12 + len(body), arg]) + word(limit) + answer + body


def exact(requests, status, response):
    """Correlate ordered judgments. This does not accept any program."""
    return bool(requests) and status == 0 and response == b"".join(requests)


def all_approved(obligations, status, response):
    # Bind ALL code, calling conventions and exact limits from the caller.
    # Refusals, even correctly proven ones, are not approvals.
    expected = [record(*o, PASS) for o in obligations]
    return exact(expected, status, response)


def launch(data, direct=False):
    command = ["lean", "--run", "ThresholdReplay.lean"]
    if not direct:
        command = ["lake", "env", *command]
    proc = subprocess.run(command, cwd=LEAN, input=data, capture_output=True, timeout=200)
    if proc.stderr:
        raise ValueError("unexpected diagnostic: " + proc.stderr[:300].decode("utf-8", "replace"))
    return proc.returncode, proc.stdout


def experiment(direct=False):
    left = (SYS, 10, BODY)
    right = (WIN, 10, OTHER)
    higher = (SYS, 11, bytes.fromhex("83 ff 0c 19 c0 f7 d8 c3"))
    a, b, c = [record(*o, PASS) for o in (left, right, higher)]
    refusals = [
        record(WIN, 10, BODY, port(SYS)),
        record(SYS, 10, OTHER, port(WIN)),
        record(SYS, 11, BODY, mismatch(11, False, True)),
        record(WIN, 9, OTHER, mismatch(10, True, False)),
        record(SYS, 10, BODY + b"\x00", OUT),
        record(SYS, 0, b"", OUT),
        record(WIN, 0xffffffff, bytes(32), OUT),
    ]
    valid = [a, b, c, *refusals, b, a]
    status, echo = launch(b"".join(valid), direct)
    need(exact(valid, status, echo), ("valid", status, echo[:120]))
    need(not all_approved([left, right], status, echo), "unrelated batch")
    # The following artifacts consist entirely of individually correct records.
    need(all_approved([left, right], status, a + b), "expected order")
    need(all_approved([left, left], status, a + a), "intended repetition")
    for name, res in (
        ("swap", b+a), ("duplicate", a+a), ("drop", a), ("extra", a+b+b),
        ("other policy", c+b), ("mixed", a + refusals[1]), ("short", (a+b)[:-1]),
    ):
        need(not all_approved([left, right], 0, res), name)
    need(not all_approved([left, right], 1, a+b), "exit code")
    need(not all_approved([], 0, b""), "empty obligations")
    print("ordered binding, repetitions and mixed judgments checked")
    # Include failures after one or more correct entries. No partial echo.
    bad = [
        ("wrong approval", a + record(SYS, 11, BODY, PASS), 1),
        ("wrong port", a + b + record(WIN, 10, BODY, port(WIN)), 1),
        ("wrong outside", record(*left, OUT), 1),
        ("wrong least input", record(SYS, 11, BODY, mismatch(10, False, True)), 1),
        ("swapped truth", record(SYS, 11, BODY, mismatch(11, True, False)), 1),
        ("reserved bytes", record(*left, PASS[:-1] + b"\x01"), 2),
        ("non-bit", record(*left, b"\x03" + word(10) + b"\x02\x00"), 2),
        ("cut", a + b[:-1], 2),
        ("empty", b"", 2),
        ("many", a * 513, 2),
        ("oversize", b"\xff" * (45 * 512 + 1), 2),
    ]
    for title, data, want in bad:
        code, reply = launch(data, direct)
        need((code, reply) == (want, b""), (title, code, len(reply)))
        print(title, code, "no echo")
    max_record = refusals[-1]
    need(launch(max_record * 512, direct) == (0, max_record * 512), "full batch")
    print("512 records / 23040 bytes checked")


if __name__ == "__main__":
    if len(sys.argv) != 1:
        raise SystemExit("run from a trusted repository without arguments")
    experiment()
