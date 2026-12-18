# Theorem 1: Dyson sufficiency for ambient initial data

This Lean development proves sufficiency in the all-ambient Dyson clause of Theorem 1 in §2 of [Mori–Zwanzig observed history](../proof.md). Given the original operator with closable observed part and the ambient semigroup of the theorem, the raw range condition (R.1), the observed range condition, and the finite-time L¹ admissibility bound (R.2) imply existence of a Dyson motion (2) for every ambient initial vector.

The development obtains a bounded lift into the original operator graph. It proves the Dyson identity for the actual classical correction, combines it with the all-hidden sufficiency theorem, and identifies the resulting trajectory with the explicit lifted path (R.3). The supplement does not separately assert the all-ambient raw equation without (R.2), the compact-submersion theorem, or the full manuscript.

Run `./verify-ambient-dyson-sufficiency.sh /absolute/path/to/.lake/packages` with Lean 4.24.0 available as `lean` or via `LEAN_BIN`. Use the prepared dependency checkout pinned by the sibling raw-range necessity kit. The verifier checks exact sibling source and dependency hashes, builds in a disposable directory, and audits both theorem statements and their axioms.
