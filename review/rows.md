# Peak memory of a joint kernel replay

One [worked example](../docs/cascade.md) ties a 12-row machine product to a ten-state policy and a 166-byte Windows ER01 image. Every row covers all 256 byte inputs. Two proof builders submit the same closed proposition to Lean. The public result is a 474-byte VC01 receipt containing every input and the calling convention. The measurement concerns proof construction, separate from the running time or memory of the native scanner.

## Two routes

* Direct. Apply the joint soundness theorem with reflexivity on the entire closed test.
* Split. For each row, extend a [proved prefix](../proof/lean/Splendida/Rows.lean) by one using reflexivity for just this row. The [driver](../proof/lean/Splendida/RowSession.lean) asks the [Lean kernel](https://github.com/leanprover/lean4/blob/v4.19.0/src/Lean/Environment.lean) to check a fresh theorem for each prefix in the same process. The closing theorem requires that the prefix covers exactly the asserted domain. Join the two claims at the identical literal table.

Partial results remain in this one environment. There is no exchange of unchecked answers between processes. Each final claim retains the exact input bytes. [Kernel controls](../proof/lean/tests/Rows.lean) exercise the constructors directly. They include zero and excess rows, an incorrect branch, a changed calling convention, a byte change to an unused mode and two separately valid theorems with **different** intermediate tables. The positive join must succeed and each of these negative submissions must fail. Replaying checks the submitted data under the model. It does not prove that the receiver or the Lean driver is free of implementation errors.

## Measurement

The exploratory direct run took 61.5985 s and peaked at 5,524,144,128 bytes. An exploratory split run peaked at 1,400,758,272 bytes. After choosing the construction, compare the frozen paths in both orders. Within each pair require a peak reduction of at least 40%, no increase in peak times elapsed time and no more than a 50% increase in elapsed time. One Windows 11 machine, Core i5-10210U, 16 GB installed memory, CPython 3.14, Lean 4.19.0, normal background activity. One process at a time.

| Pair | Method | Wall s | User s | Kernel s | Peak working set in bytes | Minimum sampled available bytes |
|---|---|---:|---:|---:|---:|---:|
| 1 | Direct | 59.7845 | 57.6719 | 2.0312 | 5523927040 | 2007912448 |
| 1 | Split | 58.6862 | 57.3594 | 1.2969 | 1400324096 | 6094651392 |
| 2 | Split | 62.1662 | 60.9062 | 1.1875 | 1404506112 | 5913133056 |
| 2 | Direct | 61.3651 | 58.6875 | 2.5781 | 5523861504 | 1889427456 |

Both pairs met all three criteria. Splitting reduced peak working set by 74.65% and 74.57%. The split route was 1.84% quicker in the first pair and 1.31% slower in the second. Peak times elapsed time was 0.249 and 0.258 times the corresponding direct product. Each process exited successfully and returned the required byte sequence. We draw no conclusion on a speed advantage.

Times run from just after process creation through the collection of its output. The Windows APIs supply [process times](https://learn.microsoft.com/en-us/windows/win32/api/processthreadsapi/nf-processthreadsapi-getprocesstimes) and [peak working set](https://learn.microsoft.com/en-us/windows/win32/api/psapi/ns-psapi-process_memory_counters). The latter is the process high-water mark, read at 250 ms intervals and once more on exit when available. The available-memory column uses sampled system readings. Peak times wall bounds a rectangle. It measures neither integrated memory use nor energy. These paired observations characterize this example and environment only.

## Construction time

This tool-assisted example began after the framing requirement and register programs already existed. From the 17:18:00 UTC construction start, the CLI build finished after 1 min 18 s. The first matching proposed table was checked after 1 min 31 s. The distinct FC01 evidence format was checked after 2 min 21 s. The first joint direct run across the standalone and two ABI cases completed after 6 min 18 s. The row-wise kernel, resource comparison and automated replay including negative cases extended this window to 19 min 16 s. The windows are cumulative elapsed times on 21 December 2026 with some concurrent work. They exclude the earlier scanner, existing proof machinery, later publication and any independent human review.

Two mistakes in the test path affected early attempts. The direct-mode option needed a separator for Lean. The equality control initially ran the generator when it meant to validate a certificate. The [functional replay](../tests/cascade_replay.py) now tests generation and validation separately. Both are required to reproduce the fixture before the incompatible certificate check.

## Reproduction

Start in the repository root with the [pinned frame inputs](https://github.com/KirtusJ/Emperor/tree/8712018476b393b8dfe05c8568a0936dce0879b8/languages/x86-64/fold/applications/frames) available under an absolute path in `$env:FRAMES`. Use 64-bit Windows CPython for the [resource sampler](../tests/cascade_memory.py). It uses the CPython process handle and aborts on low available memory or a 210 s timeout. The cross-platform functional test is in the [cascade guide](../docs/cascade.md).

```powershell
Set-Location proof/lean
lake build Splendida.RowSession
lake env lean -s 64000 --run tests/Rows.lean
lake env python -IBSO ../../tests/cascade_memory.py ../../examples/cascade "$env:FRAMES" plain split split plain
```

The default replay uses the split route. To use the direct route pass `-- --direct` immediately after `--run CascadeReplay.lean`, before the four paths. The first separator belongs to the Lean command line.
