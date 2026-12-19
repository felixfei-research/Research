# Exact observed evolution and integrated reconstruction on a closed observation space

This supplement proves (H.4) and (H.5) in [§4.2 of the original manuscript](https://github.com/felixfei-research/Research/blob/f0657509db04b00d0374c2af9c4bdb34666e8c79/physics/mathematical-physics/mori-zwanzig-observed-history/proof.md#42-the-closed-observed-equation). The ambient generator is exactly the right-derivative graph of the given strongly continuous contraction semigroup. The hidden subspace is arbitrary closed and the observed space is its orthogonal complement, with no finite-dimensionality or separability restriction.

For every initial state, (H.4) is solved on every positive finite time window in the zero-initial Sobolev class, represented by the continuous primitive of an L² derivative. The same causal readout operator works for all such initial states. The solution is the primitive of the actual observed semigroup trajectory, has the exact derivative, and is unique on that window. The initialized source vanishes for observed initial states. For observed states in the given generator graph, (H.5) is the actual full ambient Bochner reconstruction from the same unrestricted graph feedback construction, with the ordered forcing and its displayed sign. Neither theorem assumes an observed propagator, arbitrary raw hidden generator, or computational advantage. Section 4.3 and later results are not covered by this supplement.

## Verified prepared replay

Use exact Lean 4.24.0 (797c613e…) and the prepared package cache. Prepare compiled Lean outputs for [the unrestricted H.1–H.3 package](https://github.com/felixfei-research/Research/tree/ce7e1c202cac6b96c1a1de015079887cea9e6d05/physics/mathematical-physics/mori-zwanzig-observed-history/lean-feedback-unrestricted) and [the previously published finite-observation H.5 package](https://github.com/felixfei-research/Research/tree/ce7e1c202cac6b96c1a1de015079887cea9e6d05/physics/mathematical-physics/mori-zwanzig-observed-history/lean-observed-h5) (the latter supplies only reusable dimension-independent semigroup and integral facts; its finite hypotheses are not used in the new endpoint). Keep outputs from both preparations; place the new package elsewhere. Set:

- `MZOH_PUBLIC_ROOT`: exact public Research source tree for the paths in `PUBLIC-PROVIDERS.tsv`.
- `MZOH_GRAPH_SOURCE`, `MZOH_GRAPH_OLEANS`: the exact unrestricted H.1–H.3 source and compiled-output directories.
- `MZOH_LEGACY_OLEANS`: directory or colon-separated directories containing the old H.5 verified build outputs and its transitive verified providers.
- `MZOH_PACKAGES_DIR`: prepared, exact nine-dependency lock cache.
- `MZOH_LEAN`: optional absolute Lean executable (default `lean`).

Run `bash verify.sh`. The verifier checks all selected provider source bytes and package pins, compiles the two new modules into fresh temporary output and checks exact named theorem statements and axiom sets. It does not recompile providers or certify how precompiled providers were prepared. It does not download or alter the source trees or caches.
