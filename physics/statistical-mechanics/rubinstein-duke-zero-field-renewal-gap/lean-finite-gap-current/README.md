# Attained finite gap, occupancy bound, and exact current identities for Rubinstein–Duke

This source-only supplement extends the [microscopic signed-generator source](../lean/README.md) and [finite signed-spectrum package](../lean-finite-signed-spectrum/README.md) for the [paper](../rubinstein-duke-zero-field-renewal-gap.pdf).

For the actual finite chain, the positive-degree killed generator is strictly positive in its negative-generator spectrum, using a positive-peak descent through occupied configurations. Both sector minima exist and attain for d>0. Their minimum is the actual full signed spectral gap, without assuming existence, attainment or positivity of the minima. In degree zero, an invertible Bernoulli-centered monomial transform intertwines the actual occupancy generator with the killed subset generator. A finite quadratic single-site barrier and maximum-ratio comparison give the explicit lower bound 2/(n+2)^2 on every positive occupancy eigenvalue for n+1 links.

The finite current algebra in Section 4 is verified: the resistance sum and exact current-height conservation identity, cancellation of weighted instantaneous drifts, the normalized product law's stationary-generator identity, and the equilibrium mean 2ρ(1−ρ)/R of the weighted jump-square rate. The stationary-generator calculation is finite linear algebra, not construction of a continuous-time process or its martingale.

Uniform occupancy total-variation mixing, rank-stopping path argument, actual continuous-time current martingale and predictable quadratic variation, pathwise concentration, functional invariance principle, survival bounds and the final sharp cubic limit remain external. The finite spectral gap reduction, occupancy lower bound and current algebra are verified, not the whole cubic asymptotic.

## Replay

Sixteen source modules, eight new and eight byte-identical shared references to the two previous public packages; 54 distinct audits of which 30 are new. The old packages remain unchanged.

Use Python 3, Git, Lean 4.24.0 and Mathlib revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7. From this directory:

```sh
lake exe cache get
python3 replay.py
```

The runner checks the exact source order, shared source fingerprints, dependency revisions, pinned dependency source inventory and 136 toolchain modules. It builds fresh project objects in an isolated temporary workspace. No stock-source gaps were needed for the checked run; missing objects can be rebuilt from pinned source. Use --source-only-stock for fully source-built dependency replay, --packages PATH for a pinned checkout, or --cache-overlay PATH for a trusted object tree. Default per-process memory limit: 6144 MB, with sequential replay.

[SHA256SUMS](SHA256SUMS) pins package inputs; [audited-declarations.tsv](audited-declarations.tsv) records all 54 distinct explicit audits, using only propext, Classical.choice and Quot.sound. [verification.json](verification.json) gives scope and replay counts.
