# Holomorphic Wiener-space Borel germ and coefficient-source equation for Klein–Gordon

This source-only supplement extends the [formal Borel recurrence package](../lean-formal-borel-recurrence/README.md) and preserves the [pure-cubic sign certificate](../lean/README.md) for the [paper](../klein-gordon-stokes-series-pure-cubic.pdf).

The actual full odd nonlinear coefficient equation is solved by recursively constructing every finite Fourier coefficient. The noncentral equations determine the new noncentral modes; the central equation two degrees later has explicit denominator 1−6/((m+1)(m+2)). The normalization fixes the leading and translation coefficients. This gives existence and uniqueness of the normalized formal Borel solution, without assuming convergence.

The exact finite Fourier ℓ¹ algebra is submultiplicative. The beta convolution coefficient sum is bounded by 1 and by 4/m in positive Taylor degree m. For exponentially bounded odd nonlinear coefficients |c_j|≤C q^j, the entire nonlinear coefficient source preserves a geometric envelope with extra degree decay. The exact high and central recurrence then give a uniform geometric bound on the actual recursively constructed coefficients. This proves absolute summability of their Fourier ℓ¹ Taylor norms on every strictly smaller radius of a positive disk.

The finite Fourier norm is identified with the actual complete Mathlib Wiener ℓ¹ space. The constructed coefficients form a positive-radius formal multilinear power series whose actual sum is holomorphic there. The full coefficient-defined Borel source has a common positive radius; by summing the exact all-degree recurrence through continuous Fourier-coordinate functionals, every integer mode satisfies (ξ²−(n²−1))U_n(ξ)=G_n(ξ) on the common disk.

Still external are identification of this analytic coefficient-defined source with the actual straight-segment convolution integral, continuation to the first resonance, actual nonlinear source modulus there, and the Stokes-series jump and breather implication. The earlier sign certificate retains its stated inputs, and the earlier scalar first-pole estimate retains its source-modulus hypothesis.

## Replay

Thirteen modules: five new and eight byte-identical shared references to the previous packages. Thirty-eight distinct explicit audits: thirteen new. Previous packages and the manuscript remain unchanged.

Use Python 3, Git, Lean 4.24.0 and Mathlib revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7. From this directory:

```sh
lake exe cache get
python3 replay.py
```

The runner checks source order and fingerprints, package revisions, pinned dependency sources and 136 toolchain modules. It creates fresh project objects in an isolated temporary workspace. Twelve identified dependency modules are rebuilt from exact pinned source; other missing cache objects can also be rebuilt. `--source-only-stock` builds all dependencies from source, `--packages PATH` selects a pinned checkout, and `--cache-overlay PATH` selects a trusted object tree. Default sequential per-process memory limit: 6144 MB.

[SHA256SUMS](SHA256SUMS) pins package inputs; [audited-declarations.tsv](audited-declarations.tsv) records all 38 explicit audits using only the standard Lean axioms. [verification.json](verification.json) records scope and replay counts.
