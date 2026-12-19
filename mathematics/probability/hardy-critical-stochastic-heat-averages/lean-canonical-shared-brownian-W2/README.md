# Canonical Brownian-path join for the short-time Hardy mass law

The target is the quantitative short-time Wasserstein branch for the original ordered Wiener-chaos solution, in [the published proof](../proof.md) (short-time part of Theorem 1). It is not the middle, extinction or process-level statement.

The path space is continuous functions with their Borel topology. The action, exponential and factorial moments use a single Brownian path law, with all starting points obtained by deterministic translation. The time-resolved potential comes from the Gaussian heat marginals of that same law, with a null diagonal convention. Factored factorial moments are summed under Wiener integration and under integration over the spatial product ball. Haar translations give the actual sliced integrability needed for the bounds. The final statement joins the individual ordered isometries, the limiting bare covariance and the exact dilation of normalized physical mass.

The inputs are a common continuous Brownian law at generator Δ normalization; finite off-origin action and the raw stopped Feynman–Kac/ground-transform interfaces on that law; the centered heat marginal bound; ordinary Euclidean polar identities; and the individual ordered isometries, L² orthogonality, Gaussian first term, and exact noise dilation of the original solution. No uniform variance error, final Wasserstein error, Brownian existence or construction of the physical SPDE is an input.


## Verified statements and scope

`HardyCanonical.same_path_physical_short_time_w2` gives the finite-radius Wasserstein bound for the normalized centered physical ball mass at \(t>0\) and \(L=R/\sqrt t\ge2\), with the dimension-dependent rate obtained from the unit-time covariance bounds. `HardyCanonical.same_path_unit_time_ordered_chaos_w2` gives the corresponding unit-time inequality. These inequalities concern the short-time branch, not every claim of Theorem 1. The formal statement supplies the limiting reference covariance, normalization, radial integrability, ordered-chaos identities, and Gaussian first-chaos law, and does not construct the underlying laws or solution.

## Replay

With Lean 4.24.0 and compiled packages at the revisions in `lake-manifest.json`, run:

```bash
bash verify.sh /path/to/.lake/packages
```

The script checks source checksums, compiles the bundled modules in dependency order in a temporary directory, and runs the declaration and axiom audit in `VerifyHardyCanonical.lean`. No precompiled modules for this formalization are required or provided. The local source bundle contains the analytic and variance estimates as well as the final same-path join.
