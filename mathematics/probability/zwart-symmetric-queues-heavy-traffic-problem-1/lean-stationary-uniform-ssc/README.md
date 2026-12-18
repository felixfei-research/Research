# Stationary state-space collapse for a symmetric queue

`ZwartStationary.stationary_uniform_ssc_from_original_inputs` formalizes the stationary argument in Sections 1–3 of [the proof](https://github.com/felixfei-research/Research/blob/cdf48f98ef918ca572bc51d901464526b2aa1898/mathematics/probability/zwart-symmetric-queues-heavy-traffic-problem-1/proof.md). It proves that the probability of any workload–queue discrepancy exceeding `ε r` on the compact diffusion-scale horizon tends to zero for each positive `ε`. The stationary reference-rate family is an input; this is not a stationary claim at all drifts.

On finite-horizon labeled histories the proof derives the queue cap from the coarse grid, the last-eligible-arrival comparison for active residuals, and the maximal contribution of large residuals from the rare initial/arrival counts, the dyadic Chernoff and Campbell bounds, and integrable residual/service moment tails. It chooses the square-root truncation, proves convergence of its mean, and interpolates the fine-grid workload–queue difference to continuous time.

The primitive probabilistic inputs are Kelly's conditional residual law in the form of its initial count bound, binomial moment bound and coarse-grid Hoeffding estimate; the independent marked-arrival first-moment bound and the marked Campbell identity for the prearrival counts; and coarse workload tightness, fine workload modulus, mesh Poisson-arrival control and one-point truncated-residual Bernstein bounds. These are named inputs, not a machine construction of the queue, its stationary law, or the workload invariance principle. The fine mesh has order-`r` cardinality and controls only workload oscillation and arrival increments; neither the mesh hypotheses nor the Campbell identity assume state-space collapse. The proof does not formalize the empty-start change of measure or prove the workload functional limit.

Use Lean 4.24.0 and the package revisions in `lake-manifest.json`. The verifier also takes the unchanged [existing dyadic module](https://github.com/felixfei-research/Research/blob/cdf48f98ef918ca572bc51d901464526b2aa1898/mathematics/probability/zwart-symmetric-queues-heavy-traffic-problem-1/lean/ZwartDyadic.lean) from the preceding `lean/` directory.

```sh
bash verify.sh /path/to/pinned/.lake/packages ../lean/ZwartDyadic.lean
```
