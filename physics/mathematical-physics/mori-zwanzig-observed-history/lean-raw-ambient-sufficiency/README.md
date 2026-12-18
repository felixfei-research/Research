# Theorem 1: raw-equation sufficiency for ambient initial data

This Lean development proves the all-ambient sufficiency clause for the raw integrated equation (1) in §2 of [Mori–Zwanzig observed history](../proof.md). The original closed operator is given with its numerical-range bound. Under (R.1) and the original observed-range condition, the formal result provides a bounded lift into the original graph and the literal path (R.3) solving (1) for every ambient initial vector.

Neither closability of the observed operator nor the L¹ admissibility condition (R.2) is an assumption of this result. The proof reuses the original-graph continuity of the classical correction from the ambient Dyson supplement, not its Dyson existence theorem. It establishes (1) using Bochner integration inside the original closed graph and the independently verified hidden-space raw evolution. It does not assert the later compact-submersion or history theorems.

Run `./verify-raw-ambient-sufficiency.sh /absolute/path/to/.lake/packages` with Lean 4.24.0 available as `lean` or via `LEAN_BIN`. Use the prepared dependency checkout pinned by the sibling raw-range necessity kit. The verifier checks exact sibling source and dependency hashes, builds in a disposable directory, and audits both theorem statements and their axioms.
