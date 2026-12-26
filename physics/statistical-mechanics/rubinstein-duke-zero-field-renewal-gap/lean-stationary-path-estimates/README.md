# Actual occupation mixing, rank stopping, and cubic path concentration for Rubinstein–Duke

This source-only supplement extends the [microscopic signed-generator source](../lean/README.md), [finite signed-spectrum package](../lean-finite-signed-spectrum/README.md), and [attained finite gap/current package](../lean-finite-gap-current/README.md) for the [paper](../rubinstein-duke-zero-field-renewal-gap.pdf).

The actual adjacent occupation attempts and all reservoir attempts, including null events, form an exact finite transition law. A marked particle cannot overtake another occupied particle. The finite attempt-history proof gives its rank as initial rank plus left current at every live prefix and exits exactly the allowed rank interval at the first deletion. The augmented embedded attempt chain verifies the conditional first and compensated-square moments of its actual weighted current. This does not construct the continuous-time stochastic martingale.

The normalized Poisson count law and actual stationary product distribution give a path hitting bound without independence of visits. Direct finite product bounded-differences estimates for the particle number, actual height and weighted jump-square numerator yield vanishing cubic-horizon bad-visit probability; actual scaled jumps are at most 2/L² for L≥2. On a good step path, arbitrary nonnegative scaled interval durations give an integrated square-rate error at most T(2ε+4/L) from the specified limiting rate. This is a deterministic bound, not identification of continuous-time predictable quadratic variation.

Common-clock discrepancies swap in the bulk and disappear on either reset at a boundary. The actual positive quadratic site barrier contracts under the discrepancy law. For every [0,1]-valued test, the difference between the actual Poisson-count occupation expectation and normalized stationary expectation is at most 2L(L+1)² exp(−2t/(L+1)²), uniformly in initial occupation. An explicit 2(L+1)² log(L+1) burn-in gives error at most 2/(L+1), which suffices for the required uniform fast mixing. The sharper prefactor in the paper is not claimed by this supplement.

Still external: construction of the continuous-time Poisson attempt process and actual stochastic martingale, identification of its time-integrated predictable bracket, functional invariance principle, survival estimates and final sharp cubic constant. The full L³ asymptotic is not formalized.

## Replay

Thirty modules, fourteen new and sixteen byte-identical shared references to the three previous public packages. 111 distinct audits, 57 new. Previous packages remain unchanged.

Use Python 3, Git, Lean 4.24.0 and Mathlib revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7. From this directory:

```sh
lake exe cache get
python3 replay.py
```

The runner checks the exact source order, shared source fingerprints, dependency revisions, pinned dependency source inventory and 136 toolchain modules. It builds fresh project objects in an isolated temporary workspace. No stock-source gaps were needed for the checked run; missing objects can be rebuilt from pinned source. Use --source-only-stock for fully source-built dependency replay, --packages PATH for a pinned checkout, or --cache-overlay PATH for a trusted object tree. Default per-process memory limit: 6144 MB, with sequential replay.

[SHA256SUMS](SHA256SUMS) pins package inputs; [audited-declarations.tsv](audited-declarations.tsv) records all 111 distinct explicit audits, using only propext, Classical.choice and Quot.sound. [verification.json](verification.json) gives scope and replay counts.
