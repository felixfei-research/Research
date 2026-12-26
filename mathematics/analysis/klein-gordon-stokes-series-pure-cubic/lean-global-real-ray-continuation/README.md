# Global continuous real-ray continuation of the actual Klein–Gordon Borel germ

This source-only supplement extends the [exact nonlinear ray-tail and known-history forcing](../lean-exact-nonlinear-ray-tail/README.md) for the [paper](../klein-gordon-stokes-series-pure-cubic.pdf). The earlier four packages and manuscript remain unchanged.

The compactly supported causal history may jump at zero and its cutoff. Its convolution powers of order at least two are continuous by dominated Bochner convergence: the possible jump points have zero Lebesgue measure. The factorial bound proves local uniform convergence and continuity of the full nonlinear forcing and derivative kernel, with every nonlinear degree included. True Wiener convolution preserves the Fourier parity sectors through its coordinate sums and Bochner integrals.

The explicit nonlinear history forcing and continuous derivative kernel now enter the actual short-step linear Volterra equation with the nonreal diagonal resolvent. The old endpoint equation gives exact matching; the new complete source is identified with the solved source by the nonlinear tail split. Both the old and new segments satisfy every mode equation, and the enlarged field is continuous on its real parameter interval, causal, odd in its Fourier support, bounded-integrable, and cut off beyond its current endpoint.

A uniform positive step size follows because the derivative kernel at sufficiently short lags depends only on the original seed, not on the possibly large subsequent forcing. Successive exact finite nonlinear solutions agree on their common past, giving a coherent global solution on the nonnegative real parameter axis. The seed is the actual normalized holomorphic Wiener Borel germ on a positive common disk, with a proven exponential coefficient envelope, not an assumed initial solution. For every finite parameter value each Bochner fold integrand is integrable, the complete nonlinear source converges absolutely in norm, and all integer-mode equations hold.

Specifically, for c(3)=1/3, ||c(j)||≤C q^j for odd j≥3 with C,q≥0, and Im p≠0, a causal odd-mode field f exists on the real parameter axis, continuous for t≥0 and agreeing near zero with p·U(tp), where U is the actual normalized holomorphic Borel germ. For all finite t≥0 the equation in mode n is ((pt)^2−(n^2−1)) f_n(t)=N(f)_n(t) for the full shifted odd-degree source. The theorem is existence and continuity along every fixed nonreal ray. It does not prove transverse holomorphic dependence, global uniqueness, complex-domain continuation, near-resonance source modulus or common endpoint, Stokes jump, or the breather implication. The full original conjecture is outside the verified scope.

## Replay

Thirty-nine modules: ten new and twenty-nine byte-identical shared references. Ninety-six distinct explicit audits, sixteen new. Use Python 3, Git, Lean 4.24.0 and pinned Mathlib revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7:

```sh
lake exe cache get
python3 replay.py
```

The runner checks source order and fingerprints, package revisions, pinned sources and 136 toolchain modules. It creates fresh project objects in an isolated temporary workspace. Fourteen identified dependency modules are rebuilt from exact pinned source; missing cache objects can also be rebuilt. Default per-process memory limit: 6144 MB.

[SHA256SUMS](SHA256SUMS) pins inputs; [audited-declarations.tsv](audited-declarations.tsv) records all 96 explicit audits with only standard Lean axioms. [verification.json](verification.json) records scope and replay counts.
