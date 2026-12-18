# Period-cell W²,p convergence of the BGK small-amplitude family

This supplements Part I, §4 of [Critical-regularity BGK waves for the periodic Vlasov–Poisson equation](../proof.md#4-realization-by-a-smooth-exact-wave-of-the-prescribed-minimal-period), manuscript blob `7f40552c2156f53d12da287948456783058045bc`. With a strictly positive mass-one Schwartz profile (g), flat in a neighborhood of zero and with (Lambda(g)>0), the theorem `BGKEnergyOrbit.actual_BGK_W2p_period_cell` uses the signed energy construction and exact Eq. (9) rescaling to the natural minimal period (T=2\pi/\sqrt{\Lambda(g)}). It gives joint (C^2) profiles. All six classical jets of orders zero through two are spatially periodic, including the mixed derivative. For every real (1<p<\infty) their (L^p) difference from the homogeneous profile tends to zero with amplitude, with actual integrability on one spatial period times the whole velocity line.

The norm takes the (p)-th root of the sum of the six integrated (p)-th powers on ((0,T]\times\mathbb R). This is the standard (W^{2,p}) norm in the classical periodic setting: the weak derivatives are represented by these classical jets, and the period endpoints match. The Lean endpoint uses the concrete classical representation and does not build an abstract Sobolev space for arbitrary weak representatives. It retains the uniform-in-space weighted velocity (L^1) and electric field convergence. No statement about the critical-density approximation in §§2–3, embeddings at the critical index, general background or stability is encoded.

Exact public source providers:
- [Prescribed-period realization](https://github.com/felixfei-research/Research/tree/90bdf98a3c8b1c0f04b7528fa4b13248b1246590/mathematics/partial-differential-equations/critical-regularity-bgk-waves/lean-classical-prescribed-period).
- [Weighted L¹ family](https://github.com/felixfei-research/Research/tree/050701b82fcefa6ebccc32699982d9ac7f5a6874/mathematics/partial-differential-equations/critical-regularity-bgk-waves/lean-weighted-L1-wave-family).

Replay using official Lean 4.24.0 and the prepared dependency revisions of the prescribed-period manifest:
```sh
LEAN_BIN=/absolute/path/to/lean bash verify.sh /absolute/path/to/lean-classical-prescribed-period /absolute/path/to/lean-weighted-L1-wave-family /absolute/path/to/.lake/packages
```
The runner checks both exact providers, source hashes and the nine locked dependency revisions, compiles into a temporary directory, and audits named statements. It neither installs dependencies nor uses previous project OLeans.
