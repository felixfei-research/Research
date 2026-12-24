# The explicit physical annular trial quotients

Lean verification of the corresponding proof steps in [the manuscript](../manuscript.tex).

The verified radial trial calculation uses the exact hole size a=2⁻¹²⁸, outer coordinate b=3+a, and the original logarithmic and reciprocal cutoffs. The first three files establish the exact integral bounds, strict signs and their integrability. The four further files verify the actual derivative and integral integration-by-parts identity, both physical boundary terms and the cancellation at the logarithmic kink x=1, all three exact Q−N differences, positive norm integrals, and the three complete scalar radial Rayleigh quotients B+2BQ/N<3B. For the manuscript's explicit n=3, B=6π witness, this proves the radial quotient estimates, including the previously separate integration identity.

The magnetic quadratic-form radial transform and its domain/admissibility, angular orthogonality and spectral min–max principle, and disk eigenvalue comparator remain external; the general n≥3 outer-gain asymptotic is not formalized.

Replay using Lean 4.24.0 and Mathlib at revision `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`:

```sh
lake env lean -o BaurExplicitMass.olean BaurExplicitMass.lean
lake env lean -o BaurExplicitCost.olean BaurExplicitCost.lean
lake env lean -o BaurExplicitAllTrialSigns.olean BaurExplicitAllTrialSigns.lean
lake env lean -o BaurPhysicalExplicitIBP.olean BaurPhysicalExplicitIBP.lean
lake env lean -o BaurPhysicalTailTrial.olean BaurPhysicalTailTrial.lean
lake env lean -o BaurPhysicalLogTrial.olean BaurPhysicalLogTrial.lean
lake env lean -o BaurPhysicalRayleigh.olean BaurPhysicalRayleigh.lean
```

[Original verified statements and source hashes](native-audit.json). [Additional verified statements and exact source hashes](native-audit-depth.json).
