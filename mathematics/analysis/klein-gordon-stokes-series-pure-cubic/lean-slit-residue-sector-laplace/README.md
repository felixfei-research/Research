# First-pole slit remainder, sector growth and actual Laplace contour for Klein–Gordon

This source-only supplement extends the [common slit source endpoint](../lean-first-resonance-slit-common-source/README.md) for the [paper](../klein-gordon-stokes-series-pure-cubic.pdf). Prior packages and manuscript are unchanged.

For c(3)=1/3, nonnegative C,q and |c(j)|≤C q^j for odd j≥3, integration of the actual log-coordinate derivative up to the real-left endpoint and angular comparison yield the absolute full-source rate ||G(p)−Gμ||≤Lδ(1+|log δ|), δ=|p−μ| and μ=√8, on the entire principal slit. The exact all-mode equation and bounded nonresonant denominators imply ||U(p)−R/(p−μ)||≤L′(1+|log δ|), R=(2μ)⁻¹ P±3 Gμ. No nonvanishing of R is asserted.

A polynomially weighted exponential convolution envelope exp(νt)/(1+νt)^2 absorbs each actual convolution with a uniform small constant. Geometric summation of every Taylor coefficient and a first-crossing inequality with the true seed and inverse multiplier establish uniform exponential-type growth of the actual U and G for fixed closed angular subsectors, not uniform at the real-axis cut.

The actual Bochner ray Laplace transform of U exists whenever Re(zp)>ν for the specified unit ray directions p, with omitted tail bounded by B exp(−(Re(zp)−ν)T)/(Re(zp)−ν). The actual finite radial integral is a holomorphic primitive across the first disk and both nonreal half-planes. The local normalized clockwise indentation contribution is −2πiR with explicit norm error bounded by 2π[3ρL(1+|logρ|)+2||z||ρ||R||], for sufficiently small positive ρ and ||z||ρ≤1; finite arcs are exactly differences of the truncated actual primitives at their endpoints. These do not yet prove cancellation of all bank connectors, the full infinite lateral-ray jump, absolute convergence of the Stokes series, identification with physical unstable/stable inner solutions, or the breather conclusion.

## Replay

112 modules: 12 new and 100 byte-identical shared references. 201 distinct explicit audits, 13 new. Use Python 3, Git, Lean 4.24.0 and pinned Mathlib revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7:

```sh
lake exe cache get
python3 replay.py
```

The runner checks source order and fingerprints, package revisions, pinned sources and 137 toolchain modules. It creates fresh project objects in an isolated temporary workspace. Sixteen identified dependency modules are rebuilt from exact pinned source; missing cache objects can also be rebuilt. Default per-process memory limit: 6144 MB.

[SHA256SUMS](SHA256SUMS) pins inputs; [audited-declarations.tsv](audited-declarations.tsv) records all 201 explicit audits with only standard Lean axioms. [verification.json](verification.json) records scope and replay counts.
