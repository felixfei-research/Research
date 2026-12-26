# Pole-free first-resonance disk and real-left nonlinear source limit for Klein–Gordon

This source-only supplement extends the [common nonreal complex-domain continuation](../lean-complex-domain-continuation/README.md) for the [paper](../klein-gordon-stokes-series-pure-cubic.pdf). The preceding packages and manuscript are unchanged.

For odd Fourier indices the first noncentral spectral denominator corresponds to n²−1=8. Before this resonance, the true diagonal inverse is uniformly bounded on compact ray steps avoiding the origin and is holomorphic in the direction parameter, including real directions. Analytic nonlinear history dependence and the exact short-step Volterra equation give genuine finite histories on nearby directions. Agreement on the dense set of nonreal directions identifies the analytic extensions and glues them to the original normalized germ and both existing half-plane fields.

For c(3)=1/3, nonnegative C,q and |c(j)|≤C q^j for odd j≥3, the combined theorem gives a single Wiener-valued field U holomorphic on the union of the open half-planes and the open disk |p|²<8. It agrees with the normalized germ on a neighborhood of zero. At each nonzero p in this union the actual complex straight-segment Bochner fold integrands are interval-integrable and the full odd nonlinear source is absolutely norm-summable, with (p²−(n²−1)) U_n(p)=N(U)_n(p) in every integer mode.

On the positive real ray approaching μ=√8, the genuine nonlinear history split gives the full source G as fixed interior-cutoff forcing plus a Volterra integral with the true linearly vanishing derivative kernel. For 1≤t<μ, the actual Wiener field satisfies ||U(t)||≤3||G(t)||/(μ−t). The ratio (t−s)/(μ−s) stays bounded on the real left interval, and a sufficiently short final interval bounds the source uniformly. Dominated convergence of the moving upper-limit Bochner integral then gives a finite Wiener-norm limit of G as t approaches μ from the real left. This is a limit of the full nonlinear source, not a boundedness or removable-pole assertion for U. The common complex two-bank limit, logarithmic complex modulus, sectorial growth, Stokes jump and breather implication remain outside this formalized scope.

## Replay

Seventy-three modules: fifteen new and fifty-eight byte-identical shared references. One hundred fifty-three distinct explicit audits, twenty-one new. Use Python 3, Git, Lean 4.24.0 and pinned Mathlib revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7:

```sh
lake exe cache get
python3 replay.py
```

The runner checks source order and fingerprints, package revisions, pinned sources and 136 toolchain modules. It creates fresh project objects in an isolated temporary workspace. Fourteen identified dependency modules are rebuilt from exact pinned source; missing cache objects can also be rebuilt. Default per-process memory limit: 6144 MB.

[SHA256SUMS](SHA256SUMS) pins inputs; [audited-declarations.tsv](audited-declarations.tsv) records all 153 explicit audits with only standard Lean axioms. [verification.json](verification.json) records scope and replay counts.
