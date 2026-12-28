# Actual occupation mixing, killed survival, and conditional cubic gap for Rubinstein–Duke

This source-only supplement extends the [microscopic signed-generator source](../lean/README.md), [finite signed-spectrum package](../lean-finite-signed-spectrum/README.md), and [attained finite gap/current package](../lean-finite-gap-current/README.md) for the [paper](../rubinstein-duke-zero-field-renewal-gap.pdf).

The actual adjacent occupation attempts and all reservoir attempts, including null events, form an exact finite transition law. A marked particle cannot overtake another occupied particle. The finite attempt-history proof gives its rank as initial rank plus left current at every live prefix and exits exactly the allowed rank interval at the first deletion. The augmented embedded attempt chain verifies the conditional first and compensated-square moments of its actual weighted current. This does not construct the continuous-time stochastic martingale.

The normalized Poisson count law and actual stationary product distribution give a path hitting bound without independence of visits. Direct finite product bounded-differences estimates for the particle number, actual height and weighted jump-square numerator yield vanishing cubic-horizon bad-visit probability; actual scaled jumps are at most 2/L² for L≥2. On a good step path, arbitrary nonnegative scaled interval durations give an integrated square-rate error at most T(2ε+4/L) from the specified limiting rate. This is a deterministic bound, not identification of continuous-time predictable quadratic variation.

Common-clock discrepancies swap in the bulk and disappear on either reset at a boundary. The actual positive quadratic site barrier contracts under the discrepancy law. For every [0,1]-valued test, the difference between the actual Poisson-count occupation expectation and normalized stationary expectation is at most 2L(L+1)² exp(−2t/(L+1)²), uniformly in initial occupation. An explicit 2(L+1)² log(L+1) burn-in gives error at most 2/(L+1), which suffices for the required uniform fast mixing. The sharper prefactor in the paper is not claimed by this supplement.

The actual killed one-mark transition is the normalized finite attempt average. Poisson mixing of its iterates gives the finite-time sub-Markov law. The attained lowest one-mark eigenvalue now gives the worst-start lower and reversible-mean upper bounds on survival, through a weighted finite Hermitian decomposition. The reversible initial occupation is size-biased by particle number and is uniform on occupied ranks conditionally on occupation. For any bounded [0,1] occupation test its deviation from ordinary product occupancy is bounded by sqrt(Lρ(1−ρ))/(2ρL), where ρ=2d/(2d+1).

For every word of actual native attempts, the surviving initial marks are exactly the integer rank interval obtained by intersecting each allowed rank interval translated by its cumulative left current, with the evolving occupation number. Its exact size is the nonnegative integer part of upper+1−lower. The actual killed kernel iterates equal normalized word expectations; after Poisson mixing, the reversible mean survival differs from the product-start expectation of the exact surviving rank fraction by the preceding explicit size-bias bound. Empty initial occupation contributes zero.

The final declaration proves the sharp cubic limit for the actual full signed microscopic generator **conditionally** on two stochastic block comparisons and subcubic nonnegative burn-in. For each positive rate slack, the worst-start survival at burn-in plus L³T has an eventual upper bound C exp(−(γ−ε)T), and reversible mean survival at L³T has an eventual lower bound c exp(−(γ+ε)T), for each fixed T≥1, with positive prefactors independent of T and γ=π²/(2d). The native finite spectral sandwich absorbs the prefactors and the exact occupancy gap lower bound yields the full signed gap.

Still external: the continuous-time sample-path martingale and its true predictable quadratic variation, martingale functional invariance principle, Brownian survival/range limits, and derivation of those stochastic block comparisons. The cubic asymptotic is therefore not unconditionally formalized.

## Replay

Forty-five modules, twenty-nine local and sixteen byte-identical shared references to the three previous public packages. 162 distinct explicit audits, including 51 in fifteen added modules. Previous packages remain unchanged.

Use Python 3, Git, Lean 4.24.0 and Mathlib revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7. From this directory:

```sh
lake exe cache get
python3 replay.py
```

The runner checks the exact source order, shared source fingerprints, dependency revisions, pinned dependency source inventory and 136 toolchain modules. It builds fresh project objects in an isolated temporary workspace. The entire 45-module project was freshly replayed from one empty workspace against the exact previously checked pinned binary closure. All 90 project object/interface files matched the separate frozen replays, and all 4792 stock artifacts were rechecked. The portable runner’s input and project-source admission checks passed, but its full package checkout revision/source validation was not rerun for this supplement because the full checkout was unavailable. Missing objects can be rebuilt from pinned source. Use --source-only-stock for fully source-built dependency replay, --packages PATH for a pinned checkout, or --cache-overlay PATH for a trusted object tree. Default per-process memory limit: 6144 MB, with sequential replay.

[SHA256SUMS](SHA256SUMS) pins package inputs; [audited-declarations.tsv](audited-declarations.tsv) records all 162 distinct explicit audits, using only propext, Classical.choice and Quot.sound. [verification.json](verification.json) gives scope and replay counts.
