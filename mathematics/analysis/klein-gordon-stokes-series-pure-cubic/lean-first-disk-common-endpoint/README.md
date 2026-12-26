# Common first-disk interior source endpoint and residue norm limit for Klein–Gordon

This source-only supplement extends the [first-resonance disk and real-left source limit](../lean-first-resonance-real-left/README.md) for the [paper](../klein-gordon-stokes-series-pure-cubic.pdf). The preceding packages and manuscript are unchanged.

The scaled complex rays use the actual common holomorphic Borel field, and their complete nonlinear source obeys the exact mode equation. Bounds for the genuine cutoff forcing and linearly vanishing derivative kernel, together with the radial inverse bound 3/(μ−|p|t) for μ=√8, yield a uniform bound of the full nonlinear source over the entire annulus 2≤|p|<μ. This estimate has no dependence on the argument of p.

For c(3)=1/3, nonnegative C,q and |c(j)|≤C q^j for odd j≥3, the actual cutoff history is a continuous history-Banach-space-valued map on the closed disk when the cutoff is strictly below the final ray time. The full cutoff source and actual derivative-kernel evaluations are continuous in direction. Dominated convergence of the actual full nonlinear Volterra split gives a finite Wiener-norm limit at every point p0 with |p0|=μ as p approaches p0 through the entire open disk. The limit Gμ at the positive resonance is the same as the real-left limit.

The projection P onto Fourier modes ±3 gives the exact estimate ||(p−μ)U(p)−(p+μ)^(-1)P G(p)||≤|p−μ| ||G(p)|| throughout that annulus. Hence (p−μ) U(p) converges in Wiener norm to (2μ)^(-1)P Gμ as p approaches μ from inside the disk. This does not prove that the residue is nonzero, or that U admits a meromorphic or slit-domain expansion. The exterior slit common two-bank limit, logarithmic complex modulus, sectorial growth, Stokes jump and breather implication remain outside the verified scope.

## Replay

Eighty-one modules: eight new and seventy-three byte-identical shared references. One hundred sixty-four distinct explicit audits, eleven new. Use Python 3, Git, Lean 4.24.0 and pinned Mathlib revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7:

```sh
lake exe cache get
python3 replay.py
```

The runner checks source order and fingerprints, package revisions, pinned sources and 136 toolchain modules. It creates fresh project objects in an isolated temporary workspace. Fourteen identified dependency modules are rebuilt from exact pinned source; missing cache objects can also be rebuilt. Default per-process memory limit: 6144 MB.

[SHA256SUMS](SHA256SUMS) pins inputs; [audited-declarations.tsv](audited-declarations.tsv) records all 164 explicit audits with only standard Lean axioms. [verification.json](verification.json) records scope and replay counts.
