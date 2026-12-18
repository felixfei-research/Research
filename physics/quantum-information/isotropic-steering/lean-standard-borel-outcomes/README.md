# Lean certificate: standard-Borel outcomes for isotropic steering

This verifies the finite-to-standard-Borel outcome extension in Section 7 of [the paper](../isotropic-steering.md). The input is the finite-parent realizability proved earlier in the paper: for each measurable finite partition of the outcome space, a Markov response over the *same* parent measure has the target coarse-grained trace and quadratic moment measures. The theorem holds for any fixed probability law on the compact space of rank-one projections of unit vectors, including the paper's Haar law.

The proof constructs finite measurable metric quantizers, a compact weak cluster law, and the exact ray marginal and weighted label measures. The trace forces concentration in the Borel image of the label space; measurable pullback and disintegration then construct an actual Markov response. The endpoint `IsotropicBorel.ray_outcome_response` states on every measurable label set the trace and all complex-vector quadratic moment identities for the concrete rank-one projectors. It does not prove the finite-outcome visibility threshold or optimality.

## Prepared-cache replay

Use Lean 4.24.0 (compiler commit `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`) and a trusted prepared dependency cache with the revisions in `DEPENDENCIES.txt`, including Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. From this directory run:

```sh
LEAN_BIN=/path/to/lean bash verify.sh /path/to/.lake/packages
```

The verifier checks exact local Lean source bytes and dependency revisions, compiles into fresh scratch space, and checks five named kernel axiom reports. It does not download or modify dependencies.
