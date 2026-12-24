# The integrable boundary flux and exact normalization

Lean verification of the corresponding proof steps in [the manuscript](../brownian-wedge-occupation.tex).

Verifies the actual singular radial integral for every fixed α>0, the logarithmic cutoff and both ray bracket terms, and a uniform integrable time majorant with a small positive power slack given the physical kernel bounds. Positive time flux, monotone truncation and full integral convergence follow. It also verifies the actual Gamma Laplace transform, cumulative power density and exact normalization of the tail coefficient, and the conditional allowance-ratio limit given the stated measure convergence.

The original Brownian/Feynman–Kac kernel derivation, boundary geometry, near and far estimates, flux identity, hard and soft entrance laws, Tauberian uniqueness and full path tightness and convergence remain external. Sharper logarithmic exponents are not claimed by the slack estimate.

Replay using Lean 4.24.0 and Mathlib at revision `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`:

```sh
lake env lean -o WedgeBoundaryRadialIntegral.olean WedgeBoundaryRadialIntegral.lean
lake env lean -o WedgeBoundaryFluxTail.olean WedgeBoundaryFluxTail.lean
lake env lean -o WedgeBoundaryFluxIntegral.olean WedgeBoundaryFluxIntegral.lean
lake env lean -o WedgeFluxTauberianNormalization.olean WedgeFluxTauberianNormalization.lean
```

[Verified statements and exact source hashes](native-audit.json).
