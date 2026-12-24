# The explicit annular witness at n = 3

Lean verification of the real integral estimates in [the manuscript](../manuscript.tex).

For the explicit annular witness at n = 3, B = 6π and a = 2⁻¹²⁸, verifies the actual weights and cutoff functions, lower mass integrals, exact reciprocal integrals and upper hole costs, and the strictly negative three real trial numerators. Compact-interval continuity discharges all six integrability inputs of these estimates.

The radial ground-state transform and integration-by-parts identity, physical form domain, disk eigenvalue count and angular min–max remain external. This supplement does not prove the full arbitrary-n theorem or address the simply connected problem.

Replay using Lean 4.24.0 and Mathlib at revision `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`:

```sh
lake env lean -o BaurExplicitMass.olean BaurExplicitMass.lean
lake env lean -o BaurExplicitCost.olean BaurExplicitCost.lean
lake env lean -o BaurExplicitAllTrialSigns.olean BaurExplicitAllTrialSigns.lean
```

[Verified statements and exact source hashes](native-audit.json).
