# Exact finite-range Gibbs interaction fits

Companion to §2 of [Exact Gibbs interaction fits can diverge at any prescribed rate](https://github.com/felixfei-research/Research/blob/b40695d60df942d375c5826cac0206ea3247b4ec/physics/statistical-mechanics/exact-gibbs-fit-divergence/proof.md), by Felix Dongting Fei.

`GibbsFit.Binary.exact_fit_of_stationary_binary_expectation` proves existence of an exact pressure-plus-mean minimizer in every linear space of binary local energies on a fixed contiguous block, for a shift-invariant probability measure with strictly positive mass on all words of that length. The objective uses the limit of the actual Bernoulli-normalized free-end partition for binary words, divided by the number of sites, plus the actual integral of the local energy under the target. The objective constant independent of the fitting interaction may be dropped. The pressure limit, its continuity, invariance of the objective along null directions and coercivity on a complementary space are derived rather than given as hypotheses. The package proves the existence assertion in §2; it does not prove uniqueness modulo physical equivalence, Gibbs-state existence or continuity, or the prescribed divergence theorem.

## Replay

Use official Lean 4.24.0 and already prepared compiled dependency artifacts corresponding to the clean source revisions in `dependency-revisions.txt`. The script validates those revisions and source cleanliness before and after, checks package bytes, compiles the eleven project modules serially in disposable output, and audits five declarations. It does not install dependencies or build a shared cache.

```sh
LEAN_BIN=/absolute/path/to/lean LEAN_PACKAGES=/path/to/.lake/packages bash verify.sh
```
