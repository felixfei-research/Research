# Uniform profile and variational bracketing inequalities

Lean verification of the corresponding proof steps in [the manuscript](../manuscript.tex).

Verifies the actual base-profile discriminant and lower radial coefficient inequalities, exterior constants, and the exact shifted profile residual formulas and strict signs throughout the entire range for degrees nine and ten. It also checks the physical exterior and middle matrix lower bounds, origin potential remainder, the exact Schur bound for arbitrary cell remainder, and the final uniform tail count comparison for degrees at least 180 using the certified upper coefficients.

The differential derivation of profile residuals, maximum comparison and profile theory, physical form domain, Fourier and ground-state transforms, spectral and interval Poincaré count, numerical uniform coefficient enclosures, finite interval inertia certificate and cited small-degree cases remain external. The full all-degree Morse index statement is not kernel-verified.

Replay using Lean 4.24.0 and Mathlib at revision `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`:

```sh
lake env lean -o VortexActualProfile.olean VortexActualProfile.lean
lake env lean -o VortexActualShifted.olean VortexActualShifted.lean
lake env lean -o VortexActualBracketing.olean VortexActualBracketing.lean
```

[Verified statements and exact source hashes](native-audit.json).
