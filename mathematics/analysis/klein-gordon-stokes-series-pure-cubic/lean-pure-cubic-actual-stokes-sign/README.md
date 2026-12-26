# Actual pure-cubic Stokes coefficient and nonvanishing

This source-only supplement extends [physical inner-solution matching and the Stokes series](../lean-physical-inner-stokes-matching/README.md) for the [paper](../klein-gordon-stokes-series-pure-cubic.pdf). Prior packages and manuscript are unchanged.

For the actual normalized pure-cubic Klein–Gordon recurrence, the all-mode cubic coefficient bounds, real sine coordinates, high and central mode recurrences and the finite base yield the actual third-mode limit with lower bound 37/540. The original absolutely convergent Stokes series telescopes and its imaginary part is at least 74π/135, hence nonzero, unconditionally for the actual pure cubic coefficients. The named GGSZ physical Stokes coefficient satisfies the same bound for the explicitly external GGSZ Theorem 3.3 profiles, including conversion of the published first-sine-derivative remainder bound. The existing GGSZ small fixed-σ single-bump breather exclusion criterion then applies. The published existence, analytic construction in the original sine space and PDE criterion are external, not Lean-formalized here; no assertion for arbitrary multi-bump or generalized breathers.

The original external source is Gomide, Guardia, Seara and Zeng, [On small breathers of nonlinear Klein–Gordon equations via exponentially small homoclinic splitting](https://arxiv.org/abs/2107.14566), Theorem 3.3 and Theorem 1.3. In particular the nonzero coefficient is an actual pure-cubic result, not a hypothesis. The PDE exclusion criterion is an external input; its proof is not included in this supplement.

## Replay

176 modules: 13 new and 163 byte-identical shared references. 309 distinct explicit audits, 31 new. Use Python 3, Git, Lean 4.24.0 and pinned Mathlib revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7:

```sh
lake exe cache get
python3 replay.py
```

The runner checks source order and fingerprints, package revisions, pinned sources and 137 toolchain modules. It creates fresh project objects in an isolated temporary workspace. Sixteen identified dependency modules are rebuilt from exact pinned source; missing cache objects can also be rebuilt. Default per-process memory limit: 6144 MB.

[SHA256SUMS](SHA256SUMS) pins inputs; [audited-declarations.tsv](audited-declarations.tsv) records all 309 explicit audits with only standard Lean axioms. [verification.json](verification.json) records scope and replay counts.
