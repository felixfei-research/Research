# Holomorphic complex-domain continuation of the actual Klein–Gordon Borel germ

This source-only supplement extends the [global real-ray continuation](../lean-global-real-ray-continuation/README.md) for the [paper](../klein-gordon-stokes-series-pure-cubic.pdf). The preceding packages and manuscript are unchanged.

The transverse direction parameter now enters the bounded Wiener resolvent holomorphically, on local neighborhoods of any nonreal direction. History products and multilinear convolution operators identify the full odd nonlinear source as an analytic map on the Banach space of continuous segment histories. The causal linear Volterra equation with this actual history-dependent forcing and kernel is solved through an analytic inverse, and exact short-step matching preserves the normalized germ and all mode equations. Finite iteration covers every desired finite real parameter interval. Global uniqueness in the normalized continuous-ray class proves that the local parameter solutions are the actual canonical rays.

For c(3)=1/3, nonnegative C,q and |c(j)|≤C q^j for odd j≥3, the canonical ray field f_p(t) continues the actual Borel germ. Positive ray covariance follows by rescaling each convolution fold and the entire nonlinear source; uniqueness then identifies f_p(t)=p·U(tp) for t≥0, where U(z)=z⁻¹·f_z(1) for nonreal z. The resulting single Wiener-valued U is holomorphic on the union of the open upper and lower half-planes, with agreement on a whole neighborhood of 0 with the actual normalized Borel germ. No separate choice of seed radius for individual ray points is assumed in this overlap.

At every nonreal p the actual complex straight-segment Bochner fold integrands are interval-integrable, the odd nonlinear source series is absolutely norm-summable, and every Fourier coefficient satisfies (p²−(n²−1)) U_n(p)=N(U)_n(p). The field is not claimed to continue across any nonzero real point. Uniform boundary/sectorial near-real estimates, the first resonance source modulus and common endpoint, the Stokes jump and breather consequence are not proved here. The full paper remains outside the verified scope.

## Replay

Fifty-eight modules: nineteen new and thirty-nine byte-identical shared references. One hundred thirty-two distinct explicit audits, thirty-six new. Use Python 3, Git, Lean 4.24.0 and the pinned Mathlib revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7:

```sh
lake exe cache get
python3 replay.py
```

The runner checks source order and fingerprints, package revisions, pinned sources and 136 toolchain modules. It creates fresh project objects in an isolated temporary workspace. Fourteen identified dependency modules are rebuilt from exact pinned source; missing cache objects can also be rebuilt. Default per-process memory limit: 6144 MB.

[SHA256SUMS](SHA256SUMS) pins inputs; [audited-declarations.tsv](audited-declarations.tsv) records all 132 explicit audits with only standard Lean axioms. [verification.json](verification.json) records the scope and replay counts.
