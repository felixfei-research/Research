# The acoustic, infrared and signed-momentum bounds

Lean verification of the corresponding proof steps in [the manuscript](../manuscript.tex).

The exact scalar odd-Weyl trial and supporting-line arguments yield the improved parabola and radial acoustic slack under the stated trial and support hypotheses. The actual dispersion and angular inequalities, cubic slack and singular angular integral give the infrared denominator estimate. Odd Bochner shell cancellation, full norm-square defect and signed velocity bound are verified; given the paper's signed-tail and weighted infrared estimates, the final inequality implies an explicit finite momentum bound.

Physical Fock, Weyl, resolvent and pull-through representations, uniform trial coefficient and actual support existence, regulator limits and compactness, ultraviolet dressing and actual signed-tail integral estimates, physical radial reduction and momentum recovery, and the full energy-threshold theorem remain external.

Replay using Lean 4.24.0 and Mathlib at revision `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`:

```sh
lake env lean -o PolaronStrictAcoustic.olean PolaronStrictAcoustic.lean
lake env lean -o PolaronAngularInfrared.olean PolaronAngularInfrared.lean
lake env lean -o PolaronSignedMomentum.olean PolaronSignedMomentum.lean
```

[Verified statements and exact source hashes](native-audit.json).
