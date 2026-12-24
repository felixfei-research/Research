# The multiscale logarithmic lower-bound steps

Lean verification of the corresponding proof steps in [the manuscript](../manuscript.tex).

The actual geometric scales and labels, good-cell count and pairing, finite prefix convolution, two orthogonal gradient-family estimates and reciprocal costs give the multiscale m² and logarithm-squared inequalities under the stated physical estimates. The final logarithmic cutoff and two-branch pair-denominator optimization use the actual cube identity for the power-log scale.

Sobolev and streamfunction construction, physical cutoffs and integration by parts, the original gradient-family orthogonality and prefix bounds, physical variational dual norm and normalization, the sufficiently small parameter choice, and the underlying PDE lower and upper results remain external.

Replay using Lean 4.24.0 and Mathlib at revision `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`:

```sh
lake env lean -o WallHeatActualScales.olean WallHeatActualScales.lean
lake env lean -o WallHeatPrefixCost.olean WallHeatPrefixCost.lean
lake env lean -o WallHeatActualDualCost.olean WallHeatActualDualCost.lean
lake env lean -o WallHeatLogMultiscale.olean WallHeatLogMultiscale.lean
lake env lean -o WallHeatSharpOptimization.olean WallHeatSharpOptimization.lean
```

[Verified statements and exact source hashes](native-audit.json).
