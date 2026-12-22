# Checking ordered certificates with less copying

[Rules and limits](../docs/order.md) · [Checker](../src/order.rs) · [Boundary tests](../tests/order_fast.rs) · [Earlier measurements](order.md)

For 12,800 checks of 20 supplied proofs, two runs gave median paired speed ratios of **1.580× and 1.628×** with one worker and **1.366× and 1.340×** with four workers. A batch of 20 proofs showed no consistent gain. The one-worker median for that small batch rose from 19.379 to 19.926 ms in the first run.

### What changed

The comparison starts at `3a8ac9daa874eeea330b6314bc44caceccec1fe3`. The two `src/order.rs` Git blobs are `68f19146b614c36578aa7ccd039b7f515d309481` and `46ff60fb9b0c5325c5e2846ab0265d5fd5914a1e`. Both executables use the same proof format, workspace capacity, release settings and worker code.

* Only live keys and coefficients move between scratch slots. When adding to a zero polynomial, the checker can copy the addend. A new largest key can be appended without searching. Subtraction still checks for coefficient overflow before reporting a capacity failure.
* The degree calculation sums adjacent four-bit exponents in larger lanes. Intermediate sums are bounded by 30, 60 and 120 even on an arbitrary 32-bit input. Each pair still costs one product before the degree test. Left and right keys retain their iteration order. No packed keys are added until the degree test passes.
* The text scan checks each separator against the preceding byte. After matching the complete receiver statement, only the remaining lines need validation. If the bytes differ, the checker validates the entire evidence so malformed text still takes precedence over a binding error.

### Correctness checks

The 15 targeted Rust tests passed in debug and release. The five new tests also passed when compiled against the original checker. They enumerate all 12,870 exponent vectors of degree at most eight, reject another factor on each degree-eight vector, and check zero capacity, cancellation, workspace reuse and error priority. A proof using a larger caller workspace spends exactly 262,144 pairs. With one more product, the work limit takes precedence over coefficient overflow.

The [replay](../tests/order_replay.py) checked the examples and 5,174 mixed rows with 1, 2, 3, 4 and 7 workers. Compared across versions, the complete batch output matched byte for byte, including reported work and refusal details.

A separate comparison enumerated all one-bit edits of the 29 supplied pairs, including the two under `limits/`. For each evidence bit it changed that bit alone. For each statement bit it tried both the receiver alone and the receiver plus the matching embedded bit. Batches of at most 8,192 rows used one worker. Exit codes and complete output agreed on all 88,256 rows. There were 87,819 rejections, two limit refusals, 234 proofs and 201 refutations. Some edits change a statement and its bound copy together or leave a valid alternative witness. The Python integer oracle rechecked all 435 successful rows. It checks the algebra of successful answers and shares the supplied inputs. These finite checks leave general equivalence open.

```sh
cargo test --offline --locked --test order --test order_fast --bin splendida-order
cargo test --release --offline --locked --test order --test order_fast --bin splendida-order
cargo build --release --offline --locked --bin splendida-order
python -IBSO tests/order_replay.py target/release/splendida-order
```

### Complete process timing

Windows x86-64, Core i5-10210U, eight logical processors, Rust 1.100.1 GNU, Python 3.14.7. This was an actively shared host with other builds and measurements. The two worker counts ran in separate series. Compare versions within a row. Different load across rows makes a worker-scaling inference unreliable.

Each row used the same SPB1 packet for both executables, one untimed run per executable and 12 adjacent timed pairs, six in each order. Elapsed times include launch, pipes, scheduling, checking, formatting and exit. Packet construction and output validation were outside the timer. Every timed result had to match the reference bytes, expected exit code and empty stderr. The table gives the first run. The ratio is the median of the 12 individual before/after ratios. Each time column is a separate median.

| Workers | Packet | Rows | Before ms | After ms | Paired ratio | Range | Faster pairs |
| ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | Short | 20 | 19.379 | 19.926 | 1.003 | 0.819–1.219 | 6/12 |
| 1 | Proofs | 12,800 | 225.380 | 154.970 | 1.580 | 1.326–1.905 | 12/12 |
| 1 | Refutations | 12,796 | 93.531 | 61.279 | 1.538 | 1.438–2.859 | 12/12 |
| 1 | Mixed | 12,288 | 76.930 | 47.077 | 1.642 | 1.589–1.770 | 12/12 |
| 1 | Dense | 1,024 | 180.117 | 102.115 | 1.788 | 1.505–1.964 | 12/12 |
| 4 | Short | 20 | 10.220 | 10.141 | 1.007 | 0.922–1.098 | 6/12 |
| 4 | Proofs | 12,800 | 67.087 | 48.700 | 1.366 | 1.259–1.509 | 12/12 |
| 4 | Refutations | 12,796 | 49.400 | 35.523 | 1.407 | 1.207–1.482 | 12/12 |
| 4 | Mixed | 12,288 | 64.028 | 45.764 | 1.402 | 1.203–1.902 | 12/12 |
| 4 | Dense | 1,024 | 137.483 | 82.550 | 1.668 | 1.538–1.764 | 12/12 |

The reproduction script below ran a second series on the same machine. In packet order (short, proofs, refutations, mixed, dense) its median ratios were 1.106, 1.628, 1.626, 1.593 and 1.804 with one worker and 1.070, 1.340, 1.358, 1.404 and 1.799 with four. The revised checker lost three large-batch pairs in that series. Their ratios were 0.916 for one-worker proofs, 0.779 for one-worker mixed and 0.939 for four-worker refutations. Across the two series, the revision was faster in 189 of 192 large pairs and 30 of 48 short pairs.

The short packet contains the 20 top-level supplied proofs once each. The larger proof packet repeats them 640 times. The refutation packet repeats the seven top-level counterexamples 1,828 times. The mixed packet repeats the replay generator’s 512 groups of four cases six times. The dense packet repeats a single proof with 32 squares of the sum of eight variables. Repetition measures checking throughput for these inputs. It provides no estimate for fresh problems, search performance or other machines.

<details>
<summary>Reproduce the paired runs and one-bit comparisons</summary>

Build each version with the release command above and keep both executables. Save this snippet as a Python script and run it from the repository root with paths to the original and revised executables as its two arguments.

```python
from pathlib import Path
import random, statistics, subprocess, sys
from time import perf_counter_ns

sys.path.insert(0, str(Path("tests").resolve()))
from order_measure import records
from order_replay import EXAMPLES, FLAGS, frame, generated, oracle, require

before, after = (Path(arg).resolve() for arg in sys.argv[1:])
proofs = records()
refs = [(p.with_suffix(".spo1").read_bytes(), p.read_bytes(), 2)
        for p in sorted(EXAMPLES.glob("*.spx1"))]
p = "a b + c + d + e + f + g + h +"
s = f"SPO1 R a b c d e f g h\ngoal ge {p} {p} * 32 *\n".encode()
e = (b"SPE1\n" + s + b"at 0 0 0 0 0 0 0 0\nscale 1\n"
     + f"square 1 {p}\n".encode() * 32)
require(oracle(s, e) == 0, "dense proof")
packets = [("short", proofs, 0), ("proofs", proofs * 640, 0),
           ("refutations", refs * 1828, 2),
           ("mixed", list(generated(random.Random(711839))) * 6, 1),
           ("dense", [(s, e, 0)] * 1024, 0)]

def run(exe, workers, data, code):
    start = perf_counter_ns()
    r = subprocess.run([exe, "batch", str(workers)], input=data,
                       capture_output=True, timeout=30)
    ns = perf_counter_ns() - start
    require(r.returncode == code and not r.stderr, "process failure")
    return ns, r.stdout

for workers in (1, 4):
    rng = random.Random(671)
    for name, jobs, code in packets:
        data = frame(jobs)
        ref = run(before, workers, data, code)[1]
        lines = ref.splitlines()
        require(len(lines) == len(jobs), "row count")
        for i, (_, _, rc) in enumerate(jobs):
            require(lines[i].startswith(f"{i} {FLAGS[rc]} ".encode()), "verdict")
        require(run(after, workers, data, code)[1] == ref, "warmup")
        order = [0, 1] * 6
        rng.shuffle(order)
        ratios = []
        for first in order:
            times = [0, 0]
            for k in (first, 1 - first):
                times[k], out = run((before, after)[k], workers, data, code)
                require(out == ref, "output mismatch")
            print(workers, name, first, *times)
            ratios.append(times[0] / times[1])
        print(statistics.median(ratios), min(ratios), max(ratios))

from collections import Counter
from itertools import batched  # Python 3.12+

def edits(raw):
    for i, b in enumerate(raw):
        for bit in range(8):
            yield raw[:i] + bytes([b ^ (1 << bit)]) + raw[i + 1:]

def changes():
    for f in sorted(EXAMPLES.rglob("*.spo1")):
        s = f.read_bytes()
        p, = [f.with_suffix(ext) for ext in (".spe1", ".spx1")
              if f.with_suffix(ext).is_file()]
        e = p.read_bytes()
        require(e[5:].startswith(s), "fixture binding")
        for edit in edits(e):
            yield s, edit, None
        for edit in edits(s):
            yield edit, e, None
            yield edit, e[:5] + edit + e[5 + len(s):], None

counts = Counter()
for jobs in batched(changes(), 8192):
    data = frame(jobs)
    ref = run(before, 1, data, 1)[1]
    require(run(after, 1, data, 1)[1] == ref, "mutation mismatch")
    lines = ref.splitlines()
    require(len(lines) == len(jobs), "row count")
    for i, (s, e, _) in enumerate(jobs):
        index, flag, *_ = lines[i].decode().split()
        require(int(index) == i, "row position")
        if flag in ("PROVED", "REFUTED"):
            require(FLAGS[oracle(s, e)] == flag, "oracle")
        counts[flag] += 1
print(counts)
```

</details>

<details>
<summary>Paired observations from both runs</summary>

Each entry gives before/after in 100 ns ticks. B means before ran first and A means after ran first. Read each group in row order. The first block underlies the table.

```text
1 short
A163512/199747 B171869/170122 B187732/198944 A243555/208096
A248013/297065 B282151/231440 B193155/178995 A179717/180613
A193868/199568 B193712/190005 B201774/202874 A212288/197147
1 proofs
B2788944/1582487 A2326169/1431581 A2697016/1621174 A2191669/1640767
A2315923/1566739 A2416916/1617298 B2139354/1594750 B2497449/1532654
A1951025/1471423 B1655823/909104 B1443387/940592 B1613368/846808
1 refutations
B798645/460230 A1162693/573822 B1810296/633094 B1043735/708052
A931978/610984 B924751/623452 A1061706/702493 A1005377/614603
B938633/652960 A837785/544764 B855956/556855 A858789/503239
1 mixed
B764786/479594 A826200/472010 A830946/469521 A773087/478718
A772130/485598 B748332/445035 A772463/441406 B740314/449174
B725429/443584 B766479/472229 B780340/460149 A760973/478936
1 dense
B1961910/998696 A1778382/1004819 A1779793/1015387 A1822549/973342
A1713873/1026913 B1743860/1078024 B2065895/1286725 B2621922/1452246
A2155493/1432532 A1958222/1071932 B1730106/955760 B1714514/941868
4 short
A109842/99995 B96113/96271 B97919/96420 A104431/96110
A99106/101728 B95575/96872 B104434/101084 A111405/117198
A109256/104447 B99964/105447 B109502/104543 A98883/107290
4 proofs
B658390/522796 A716786/545470 A715369/474046 A702298/505413
A693438/494120 A637619/474735 B653617/491868 B653073/489138
A612271/484865 B667147/475289 B675735/459551 B674594/458954
4 refutations
B494931/344853 A508382/355946 B505630/356429 B450209/372877
A488034/372135 B484102/354515 A493075/338383 A506247/348782
B507098/369652 A470096/336779 B476917/364866 A504108/340132
4 mixed
B503717/365690 A478906/344769 A571397/423378 A571053/474786
A747566/393130 B652501/461143 A672782/471644 B625970/475947
B628059/423020 B685225/481630 B704652/454142 A776285/601261
4 dense
B1390013/819775 A1442554/831218 A1507465/898405 A1381549/869551
A1282827/834005 B1403915/879113 B1293932/755436 B1186059/763314
A1299394/767168 A1446119/871880 B1368105/775509 B1323098/814255
```

The second block comes from running the reproduction script above.

```text
1 short
A231526/208678 B258884/200195 B183985/191040 A203143/196066
A276010/198814 B266068/208446 B255425/226476 A238247/220518
A197426/243989 B274597/248963 B224899/226003 A606796/327501
1 proofs
B4450896/3356161 A2668682/2526148 A2635244/1504645 A3140453/1988490
A4042194/1788551 A4031828/4401554 B4886618/1568834 B2207514/1371366
A3247468/1465805 B2171900/1319437 B2204470/1259888 B2098472/1467216
1 refutations
B1698891/1132157 A2004991/1034194 B1772577/905331 B1572765/966707
A2078638/1550956 B2631631/972689 A1540700/1106395 A2318534/1282764
B2066691/969707 A1578316/971642 B1439940/1248295 A1282199/863332
1 mixed
B1031287/685377 A1191585/560146 A1009064/644166 A1062687/658546
A1069884/648749 B1528626/1962940 A1575565/1257426 B1235310/687740
B1428103/1420825 B1360967/690056 B1073264/586004 A965847/613990
1 dense
B2050494/1345454 A2355758/1229860 A3097054/1245440 A3029852/2041227
A2528281/1413314 B2581634/1464153 B2836482/1516099 B2919432/1605529
A2729364/1672834 A2485947/1541340 B2707537/1480566 B2737144/1463713
4 short
A129652/120373 B130769/110733 B119056/107752 A118482/109012
A107450/114866 B109573/116294 B118248/104763 A103643/102483
A114799/108068 B108218/115744 B119142/116351 A119258/109750
4 proofs
B704017/567420 A863046/762179 A790393/579174 A795392/578116
A860718/623922 A807777/560558 B749771/610817 B837572/636374
A832952/591073 B738799/590023 B869879/771581 B902622/650804
4 refutations
B629279/458437 A646302/506045 B667008/467577 B550735/384051
A553377/384274 B561695/434465 A486845/380227 A495928/369170
B485130/516494 A697866/415901 B992531/433935 A544042/428098
4 mixed
B461757/369558 A493574/368558 A556508/377641 A614303/405765
A480994/368234 B547959/372478 A505085/346071 B479754/335101
B445475/350311 B493384/381170 B515531/344788 A469288/341054
4 dense
B991829/781353 A2670726/859105 A2159471/991808 A1484085/852543
A1918766/937671 B2069177/1469295 B2497827/818900 B1397203/792714
A1269204/789153 A1355009/777712 B1861479/998282 B1318235/718446
```

</details>
