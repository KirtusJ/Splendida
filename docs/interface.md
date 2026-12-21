# Binary interface · SP01

The wire format can be used by any language with lossless binary I/O. The implementation currently supports one profile. A different target, meaning or calling convention needs a distinct profile ID. Unknown IDs fail closed.

| Offset | Size | Contents |
|---|---:|---|
| 0 | 4 | Fixed bytes `53 50 30 31` |
| 4 | 4 | Receiver-selected inclusive limit as unsigned little-endian |
| 8 | 8, 9, 11 or 12 | Entire [Emperor x86-64 source](https://github.com/KirtusJ/Emperor/tree/main/languages/x86-64) |

The header belongs to the request, outside the native program. There is no text representation on the wire. Supply a single request on stdin, then close the pipe. The command reads at most 21 bytes, one beyond the longest legal request. A producer that never closes the pipe can block a caller. Set an appropriate timeout. Use binary pipes or files. The standalone executable rejects terminal use. Do not send a request through a line editor or a Unicode text stream.

| Status | Standard output | Interpretation |
|---|---|---|
| 0 | Entire request, byte for byte through EOF | Admitted under the model only if the receiver also compares the answer with its own request |
| 1 | Six bytes | Least differing unsigned input (four little-endian bytes), actual result, required result. Each result occupies one byte and is either 0 or 1 |
| 2 | Empty | Malformed request or source outside the literal grammar. No behavioral conclusion |
| 3 | Unspecified | Invocation or I/O error |
| Any other outcome | Unspecified | No decision |

Treat a status and payload disagreement as a failure. A semantic rejection must have exactly six bytes, opposite result bits and a required bit matching the receiver's own comparison. Never reuse a negative answer detached from its request. A crash, a partial reply or a positive reply from an untrusted substitute cannot be used. Trust the checker installation, dependency resolution, launch environment, pipes and local authority for the request. Keep the returned snapshot rather than reopening a path.

## A concrete disagreement

The source in [ten.sp01](../examples/ten.sp01) uses `83 FF 0B 19 C0 F7 D8 C3`. It computes unsigned x < 11. For limit 11 the correct answer is 1 at x = 11. The program gives 0. The reply is `0B 00 00 00 00 01` with status 1. The response tells an editor where to start reasoning about the discrepancy. It does not modify the program.

The [in-process API](../src/sp01.rs) offers `prove(limit, source)`, `alternatives(limit, visitor)` and `review(request)`. Borrowed proof values are valid for the given bytes and limit. The visitor can inspect candidate spellings. It cannot silently revise the original source. Users can call this API repeatedly with no process launch.
