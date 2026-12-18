# Uniqueness of exact finite-range Gibbs interaction fits

The companion `GibbsFit.Binary.exact_stationary_gibbs_fit_unique_modulo_physical_equivalence` proves the uniqueness assertion in §2 of [Exact Gibbs interaction fits can diverge at any prescribed rate](https://github.com/felixfei-research/Research/blob/b40695d60df942d375c5826cac0206ea3247b4ec/physics/statistical-mechanics/exact-gibbs-fit-divergence/proof.md) by Felix Dongting Fei. In any linear fitting space of binary energies on a fixed contiguous block and for a shift-invariant target probability with full support on those blocks, the exact pressure-plus-mean minimizer exists. Any two exact minimizers differ by a constant plus a vertex coboundary, so their expectation difference is the same under every stationary binary probability measure.

The formalization derives a positive eigenpair for the actual weighted de Bruijn transfer matrix, identifies its eigenvalue with the literal free-word pressure, and proves strict midpoint decrease unless the normalized edge weights agree. It reuses the separate Lean existence result unchanged. It does not prove divergence, uniqueness of a Gibbs infinite-volume state, or stability under standard truncations.

## Replay

Use official Lean 4.24.0 and prepared compiled artifacts for the locked clean dependency revisions in the [exact Gibbs existence package](https://github.com/felixfei-research/Research/tree/2153db320cbc10c94ef8a0e38bfe3a584e00c857/physics/statistical-mechanics/exact-gibbs-fit-divergence/lean-finite-range-optimizer). The verifier checks both sets of source bytes, verifies the dependency checkouts, compiles project files serially in disposable output, and audits six named declarations. It neither installs dependencies nor rebuilds a shared cache.

```sh
GIBBS_EXISTENCE_DIR=/path/to/exact/existence \
LEAN_BIN=/absolute/path/to/lean LEAN_PACKAGES=/path/to/.lake/packages \
bash verify-uniqueness.sh
```
