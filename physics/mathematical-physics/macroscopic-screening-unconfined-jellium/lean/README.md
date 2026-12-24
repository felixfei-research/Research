# Macroscopic conductor energy and weak response

Lean 4.24.0 · Mathlib f897ebcf72cd16f89ab4577d0c826cd14afaafc7

Exact normalized two-field ground-infimum identities, Haar weak-gradient dilation, mixed Dirichlet quadratic energy, same-ground-state secant bounds, and fixed and simultaneous weak response limits including the compact bulk probe estimate.

The physical electronic state and density model, Poisson potentials, Coulomb and transport estimates, and ground-state existence are external inputs. No fixed-size differentiability, microscopic layer or full independently verified physical transport theorem is asserted.

This is a supporting formalization of a part of the [paper](../README.md), not a formalization of its entire proof.

## Verification

The 7 modules below compiled on native arm64 macOS on 24 December 2026. All 15 named `#print axioms` checks returned only standard axioms (subsets of `propext`, `Classical.choice`, and `Quot.sound`); no `sorryAx` was reported. Source, artifact and audit-output hashes are in [native-audit.json](native-audit.json).

Compile the sources in the following order with the pinned Mathlib environment, placing compiled local modules on the Lean search path:

1. [JelliumActualTwoFieldInfima.lean](JelliumActualTwoFieldInfima.lean)
2. [JelliumActualWeakGradientDilation.lean](JelliumActualWeakGradientDilation.lean)
3. [JelliumActualMixedDirichletFields.lean](JelliumActualMixedDirichletFields.lean)
4. [JelliumActualGroundTrialSlopes.lean](JelliumActualGroundTrialSlopes.lean)
5. [JelliumActualConductorResponseScales.lean](JelliumActualConductorResponseScales.lean)
6. [JelliumActualResponseLimits.lean](JelliumActualResponseLimits.lean)
7. [JelliumActualPhysicalTransportToResponse.lean](JelliumActualPhysicalTransportToResponse.lean)
