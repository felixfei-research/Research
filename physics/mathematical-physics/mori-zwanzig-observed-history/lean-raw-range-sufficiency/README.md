# Theorem 1: raw-range sufficiency

This Lean development proves the sufficiency direction of (R.1) for the hidden-space integrated equation (1) in §2 of [Mori–Zwanzig observed history](../proof.md). Given an orthogonally projected closed Hilbert subspace, the stated numerical-range bound for the original partial operator, and a single surjective raw shift at a real parameter strictly above the growth exponent, the actual compressed operator on the original domain intersection is closed and densely defined. It generates a strongly continuous semigroup with the claimed exponential bound. The Bochner primitive belongs to the original domain and satisfies (1) for every hidden initial vector and nonnegative time.

The formal proof constructs the contractive semigroup by bounded Yosida approximants and identifies its right-derivative generator with the original graph. It does not take Lumer–Phillips as an assumption. It does not prove the forced equation, ambient-data sufficiency, or the full manuscript.

Run `./verify-raw-range-sufficiency.sh /absolute/path/to/.lake/packages` with Lean 4.24.0 available as `lean` or via `LEAN_BIN`. Use the prepared dependency checkout pinned by the sibling raw-range necessity kit. The verifier checks the exact sibling source and dependency hashes, builds in a disposable directory, and audits both theorem statements and their axioms.
