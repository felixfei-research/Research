# Exact formal nonlinear Borel recurrence and first-resonance algebra for Klein–Gordon

This source-only supplement complements the [pure-cubic sign certificate](../lean/README.md) for the [paper](../klein-gordon-stokes-series-pure-cubic.pdf).

The full odd nonlinear formal source is defined coefficient by coefficient. The actual finite Laurent Fourier algebra over the complex numbers gives the normalized leading coefficients and the exact noncentral and central recurrence multipliers. The recurrence has at most one normalized formal solution. The exact factorial Borel transform sends each formal product to its beta-weighted coefficient convolution, hence sends the full odd nonlinear source to its Borel counterpart without truncating any degree; the inverse yields formal equivalence and uniqueness. Existence is not asserted.

The precise first affected Borel source coefficient when changing a coefficient of degree m≥2 is the leading Fourier square times that change divided by (m+1)(m+2). Its central two-mode ℓ¹ output is bounded by 2/3 of the input finite Fourier ℓ¹ norm. This is an exact leading linear coefficient contraction, not an analytic Banach fixed-point argument.

The finite simplex partition gives either all weights at most 3/4 or exactly one larger weight. The other-argument estimates in the source place those arguments inside the first resonance disk. The scalar pole subtraction is exact, giving a regular-part bound once the displayed source modulus is supplied. This does not prove that modulus for the actual analytic nonlinear source.

Still external are analytic germ existence/convergence, analytic convolution and continuation, the actual first-resonance source modulus, the Stokes-series jump and the full breather implication. The former pure-cubic sign certificate still begins with its stated Wiener recurrence and boundary/jump inputs.

## Replay

Eight modules: seven new and one byte-identical shared reference to the existing public sign source. Twenty-five distinct explicit audits: twenty-three new. The original package remains unchanged.

Use Python 3, Git, Lean 4.24.0 and Mathlib revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7. From this directory:

```sh
lake exe cache get
python3 replay.py
```

The runner checks source order and fingerprints, package revisions, pinned dependency sources, and 136 toolchain modules. It creates fresh project objects in an isolated temporary workspace. Eleven identified dependency modules are rebuilt from exact pinned source in the checked replay; other missing cache objects can also be rebuilt. `--source-only-stock` builds all dependencies from source, `--packages PATH` selects a pinned checkout, and `--cache-overlay PATH` selects a trusted object tree. Default sequential per-process memory limit: 6144 MB.

[SHA256SUMS](SHA256SUMS) pins package inputs; [audited-declarations.tsv](audited-declarations.tsv) records all 25 explicit audits using only the standard Lean axioms. [verification.json](verification.json) records scope and replay counts.
