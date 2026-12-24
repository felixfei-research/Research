# Shifted-fibre estimates and radial tangency

Lean verification of the indicated part of [the manuscript](../froehlich-polaron-minimal-mass-shell-edge.tex).

Checks the physical shifted-fibre velocity estimates, the edge-null weak-form transfer under its closed-form equation and compactness hypotheses, the one-variable radial little-o and Fréchet zero edge derivative, and conditional C¹ gluing using the supplied attained velocity identity and inner regularity.

Construction of the physical Fock operator/domain, weak compactness and absence of a threshold eigenvector, actual attained velocity identities and inner analytic regularity remain external. This is not an end-to-end proof of the full dispersion theorem.

Replay using Lean 4.24.0 and Mathlib at revision `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. In a fresh working directory using the pinned dependencies, compile these files in order:

```sh
lake env lean -o FroehlichMassEdgeActualShiftedFibreTangent.olean FroehlichMassEdgeActualShiftedFibreTangent.lean
lake env lean -o FroehlichMassEdgeActualWeakFormEdgeNull.olean FroehlichMassEdgeActualWeakFormEdgeNull.lean
lake env lean -o FroehlichMassEdgeActualRadialC1Gluing.olean FroehlichMassEdgeActualRadialC1Gluing.lean
lake env lean -o FroehlichMassEdgeActualMomentumLimitAndRadialJoin.olean FroehlichMassEdgeActualMomentumLimitAndRadialJoin.lean
```

[Verified statements and exact source hashes](native-audit.json).
