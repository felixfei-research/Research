# Full nonlinear Borel integral germ and local nonreal-ray Wiener Volterra step for Klein–Gordon

This source-only supplement extends the [holomorphic Wiener germ](../lean-holomorphic-wiener-germ/README.md), [formal Borel recurrence](../lean-formal-borel-recurrence/README.md), and [pure-cubic sign certificate](../lean/README.md) for the [paper](../klein-gordon-stokes-series-pure-cubic.pdf).

The complete Wiener ℓ¹ Fourier space now has the actual absolutely summable Fourier convolution as a continuous bilinear map, exactly agreeing with finite Laurent multiplication. Products of normally convergent vector series are summed and regrouped by total degree. Integration by parts proves the exact beta-factorial integral of every pair of monomial powers. The actual straight-segment Bochner integral is then identified with the factorial coefficient convolution by an explicit summable pair-indexed norm majorant and dominated convergence.

Every odd nonlinear convolution fold is the corresponding actual iterated Bochner integral. The full nonlinear sum is absolutely convergent on a positive disk, with interchange of nonlinear power and Taylor degree justified by a summable geometric majorant. Every integer Fourier mode of the actual normalized holomorphic germ satisfies the full analytic nonlinear integral equation there. The recursion and its actual analytic series also have the required odd Fourier-mode support and even Borel-variable symmetry.

The actual nonreal-ray diagonal inverse on the complete Wiener space has a uniform explicit operator norm bound on rays away from parameter zero, exact inversion for every odd Fourier mode, and operator-norm continuity on compact segments. A linear Volterra step using the true Wiener convolution and this resolvent, supplied with continuous forcing and a linearly vanishing kernel, has a unique continuous solution under the explicit quadratic short-step norm inequality. This does not identify the supplied forcing and kernel with a split of the original nonlinear source on continued rays, nor prove holomorphic continuation.

Remaining external are that nonlinear source split and actual continuation to resonance, the quantitative near-pole source modulus and common two-bank endpoint, the Stokes jump and breather implication. The earlier pure-cubic sign certificate and conditional scalar pole-remainder estimates retain their stated hypotheses. The full Stokes-series conjecture is not formalized.

## Replay

Twenty-one modules: eight new and thirteen byte-identical shared references to the previous packages. Sixty-five distinct explicit audits, twenty-seven new. Previous packages and manuscript remain unchanged.

Use Python 3, Git, Lean 4.24.0 and Mathlib revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7. From this directory:

```sh
lake exe cache get
python3 replay.py
```

The runner checks source order and fingerprints, package revisions, pinned dependency sources and 136 toolchain modules. It creates fresh project objects in an isolated temporary workspace. Twelve identified dependency modules are rebuilt from exact pinned source; missing cache objects can also be rebuilt. `--source-only-stock` builds all dependencies from source, `--packages PATH` selects a pinned checkout, and `--cache-overlay PATH` selects a trusted object tree. Default sequential per-process memory limit: 6144 MB.

[SHA256SUMS](SHA256SUMS) pins package inputs; [audited-declarations.tsv](audited-declarations.tsv) records all 65 explicit audits with only standard Lean axioms. [verification.json](verification.json) records scope and replay counts.
