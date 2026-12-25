# The random filled-radius comparison and finite stack accounting

Lean verification of the corresponding proof steps in [the audited manuscript](https://github.com/felixfei-research/Research/blob/165a361ad13f4140f1fa6574ac3b16256b5e234b/mathematics/probability/idla-planar-positive-axis/idla-planar-positive-axis.tex).

Verifies the actual killed-probe upper and outer-bump lower sums, the exact signed disk-mean estimate for a radius on either side of the nominal radius, the penalized selection and no-near-predecessor comparison, and the inner and outer contradictions at the same random center. It also verifies the finite legal stack least-action and final configuration equality, the actual reference radial square integral and the quadratic exponential inequality.

The continuous metric-grid coupling, strong Markov exposure and termination, probabilistic estimates, the identification of the true kernel and reference angular average, geometric constraints, martingale bounds and joint Gaussian and moment convergence remain external.

Replay using Lean 4.24.0 and Mathlib at revision `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`:

```sh
lake env lean -o IDLARandomFilledCore.olean IDLARandomFilledCore.lean
lake env lean -o IDLAActualOuterSelection.olean IDLAActualOuterSelection.lean
lake env lean -o IDLAActualAbelianStack.olean IDLAActualAbelianStack.lean
lake env lean -o IDLAReferenceVariation.olean IDLAReferenceVariation.lean
```

[Verified statements and exact source hashes](native-audit.json).
