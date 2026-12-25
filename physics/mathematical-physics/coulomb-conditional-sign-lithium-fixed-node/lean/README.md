# The isolated wall cusp and strict ground-space penalty

Lean verification of the corresponding proof steps in [the audited manuscript](https://github.com/felixfei-research/Research/blob/165a361ad13f4140f1fa6574ac3b16256b5e234b/physics/mathematical-physics/coulomb-conditional-sign-lithium-fixed-node/coulomb-conditional-sign-lithium-fixed-node.tex).

Verifies the actual one-sided cusp cancellation and quadratic vanishing, the positive derivative of the exponential Hopf comparison along the inward normal and the resulting contradiction with quadratic vanishing given the comparison inequality. It also verifies the compact finite-dimensional ground sphere, strict separation from a closed positively homogeneous cone disjoint from it, the actual orthogonal projection estimate d²/(1+d²), and the consequent strict energy penalty under the stated spectral lower bound. The equal-radius signed-modulus orientation swaps sign and is one-signed in the tag fibre.

The physical Coulomb analytic decomposition and weak differential cusp identity, stratification and wall finding, weighted Hopf comparison, physical L² phase-cone closure/disjointness, realification and spectral isolation, H¹ gluing, energy preservation and Dirichlet extension remain external. This does not constitute the full Coulomb sign theorem or lithium fixed-node energy result.

Replay using Lean 4.24.0 and Mathlib at revision `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`:

```sh
lake env lean -o LithiumActualCusp.olean LithiumActualCusp.lean
lake env lean -o LithiumActualGap.olean LithiumActualGap.lean
```

[Verified statements and exact source hashes](native-audit.json).
