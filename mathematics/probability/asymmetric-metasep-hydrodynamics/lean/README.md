# The actual finite-ring directional determinant

Lean verification of the corresponding proof steps in [the manuscript](../metasep.tex).

Verifies the finite polynomial identity at the actual lattice phases, the physical sine-product weight and its single-particle update, both directed seam transformations with the exact complex multiplier, zero contributions of blocked target collisions and sorted admissible canonical sites. The final identity is the actual finite ring generator for both directions in the manuscript.

The constant total-rate clock, martingale and limiting hydrodynamic PDE, analytic boundary and no-centering results remain external.

Replay using Lean 4.24.0 and Mathlib at revision `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`:

```sh
lake env lean -o MetaSEPActualPhaseInterpolation.olean MetaSEPActualPhaseInterpolation.lean
lake env lean -o MetaSEPActualSineWeights.olean MetaSEPActualSineWeights.lean
lake env lean -o MetaSEPActualCanonicalDirectionalGenerator.olean MetaSEPActualCanonicalDirectionalGenerator.lean
```

[Verified statements and exact source hashes](native-audit.json).
