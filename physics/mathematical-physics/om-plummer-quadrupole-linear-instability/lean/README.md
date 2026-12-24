# The actual turning chart and signed response

Lean verification of the corresponding proof steps in [the manuscript](../om-plummer-quadrupole-linear-instability.tex).

The exact turning-point polynomial, energy and angular variables, action derivatives and positive Jacobian, orbit-chart rationalizations, and cancellation of the singular angular denominator are verified. The signed Floquet multiplier and twisted geometric sum give the adverse-frequency interval and finite-sum lower bound. The high-action exclusion, cross-term ratio and exact arithmetic of the Rayleigh lower bound are verified using the stated enclosure inputs. Given continuous spectral-top data with a later below-one value, there is a crossing beyond the test point.

Physical orbit parametrization, phase-volume and harmonic identities, compact response and continuity, actual directed orbit quadrature and all numerical enclosures, the physical action-tail estimates, and the Vlasov–Poisson eigenmode identification remain external. No directed numerical replay is claimed.

Replay using Lean 4.24.0 and Mathlib at revision `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`:

```sh
lake env lean -o OMActualTurningChart.olean OMActualTurningChart.lean
lake env lean -o OMActualSignedResponse.olean OMActualSignedResponse.lean
```

[Verified statements and exact source hashes](native-audit.json).
