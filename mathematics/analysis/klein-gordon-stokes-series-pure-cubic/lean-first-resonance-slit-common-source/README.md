# Common two-bank slit source endpoint and angular logarithmic modulus for Klein–Gordon

This source-only supplement extends the [first-disk source and residue norm limit](../lean-first-disk-common-endpoint/README.md) for the [paper](../klein-gordon-stokes-series-pure-cubic.pdf). The prior packages and manuscript are unchanged.

The actual full nonlinear Wiener source and derivative kernel are holomorphic on their relevant domains, and the latter vanishes linearly at zero. A finite cutoff history defines the known analytic forcing across the positive first resonance μ=√8. A logarithmic coordinate w with p=μ−exp w and |Im w|<π parameterizes a sufficiently small punctured slit disk. The exact winding-path Volterra identity is established on the real-left interval by real changes of variable and then on the full strip by holomorphic uniqueness. Control of the path length and kernel argument relative to the instantaneous pole distance, together with the actual all-mode inverse bound, yields uniform boundedness of the full source without an angular exclusion, also exterior to the first disk.

For c(3)=1/3, nonnegative C,q and |c(j)|≤C q^j for odd j≥3, differentiation of the actual winding-path integral has no moving-endpoint term because the kernel vanishes at zero. The derivative in the log coordinate satisfies ||∂_w G(μ−exp w)||≤L exp(Re w)(1+|Re w|). Along the complete two-bank slit the actual source converges in Wiener norm to the same Gμ as through the entire first disk. For δ=|p−μ| the uniform angular comparison is ||G(p)−G(μ−δ)||≤Lδ(1+|log δ|).

This does not claim a complete absolute endpoint rate, boundedness of U, nonzero residue, an exterior residue expansion, sectorial exponential estimates, a Stokes contour jump, or the full breather theorem.

## Replay

100 modules: 19 new and 81 byte-identical shared references. 188 distinct explicit audits, 24 new. Use Python 3, Git, Lean 4.24.0 and pinned Mathlib revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7:

```sh
lake exe cache get
python3 replay.py
```

The runner checks source order and fingerprints, package revisions, pinned sources and 137 toolchain modules. It creates fresh project objects in an isolated temporary workspace. Sixteen identified dependency modules are rebuilt from exact pinned source; missing cache objects can also be rebuilt. Default per-process memory limit: 6144 MB.

[SHA256SUMS](SHA256SUMS) pins inputs; [audited-declarations.tsv](audited-declarations.tsv) records all 188 explicit audits with only standard Lean axioms. [verification.json](verification.json) records scope and replay counts.
