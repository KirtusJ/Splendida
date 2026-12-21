# Baseline 0 · What a positive decision must establish

An editor or a machine holds a complete raw x86-64 source buffer. The receiver separately chooses an inclusive unsigned 32-bit limit. For an input in EDI, require exactly 0 or 1 in RAX according to whether the input is at most that limit. Assume a normal near return in 64-bit mode. Preserve the input, memory and other general registers. Pop the return address, advance RSP by eight and transfer to that address. Arithmetic flags are outside the postcondition.

The [language](https://github.com/KirtusJ/emperor-x86-64/blob/28a5514c8644de54f61d42038619972583ac4950/experiments/threshold/check.rs) fixes complete literal encodings. Its three instruction patterns with two immediate widths give six shapes. The shortest has eight bytes. No human-readable assembly, executable loader, proof script supplied by the author or call to submitted code belongs on this path.

## Request

The SP01 request consists of the bytes 53 50 30 31, four little-endian limit bytes and the entire source. The version fixes the predicate, argument register, return assumptions and grammar. Length is determined by EOF. Accept a single exact request with a zero exit code and the whole request returned unchanged. Require both conditions. No prefix or unbound yes/no verdict suffices. A received copy cannot authenticate its own checker.

## Adversarial claim review

1. Can a single mathematical theorem cover the actual byte parser and all admitted values? The earlier proof assumes a decoded operation. Demand a witness to failure for a well-formed but wrong condition. An unsupported spelling gets no claim about its behavior.
2. Does the model have an instruction-level reason for its result? Include the low-byte write, incoming arbitrary accumulator, sign extension, return and untouched observations. Explicitly list unmodeled machine behavior. A model is a stipulated interpretation.
3. Is the requested property independent of the program? Include the two incorrect mixtures, zero, maximum and wrong calling convention. A 32-bit increment of the greatest bound must not wrap. Use the [independent cases](../tests/cases.tsv) and [replay probes](../tests/replay.tsv) fixed before implementation.
4. Does the desktop retain the exact checked bytes? Reject a stale or truncated reply even if the old program computed the same function. Specify the trusted storage, transport and caller assumptions. No author-selected dependencies.
5. Separate a compiled decision from an individual kernel derivation. Examine whether the latter can consume the original binary without generating source text. A verified model alone cannot establish compiler or CPU correspondence.

A result that fails a control is held at the affected boundary. Compare the cost and coverage with full byte equality, the Rust recognizer, conventional assembly and [Rattle](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56). No speed, isolation, authenticity or deployment guarantee is presumed.
