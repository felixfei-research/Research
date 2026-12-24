# Local Coulomb regularity and radial Fourier estimates

Lean 4.24.0 · Mathlib f897ebcf72cd16f89ab4577d0c826cd14afaafc7

Actual smoothed Coulomb first and second coordinate derivatives, superharmonic Laplacian identity, fixed-system singular repulsion convergence, one-dimensional radial Fourier bounds, and tagged energy/Caccioppoli inequalities with the explicit physical pairing inputs.

The physical scaled eigenvector equation, Hardy membership and integration-by-parts hypotheses remain explicit. The ambient Hilbert-valued Fourier/Plancherel step and the full uniform pointwise Strong Scott conclusion are not established by this supplement.

This is a supporting formalization of a part of the [paper](../README.md), not a formalization of its entire proof.

## Verification

The 4 modules below compiled on native arm64 macOS on 24 December 2026. All 36 named `#print axioms` checks returned only standard axioms (subsets of `propext`, `Classical.choice`, and `Quot.sound`); no `sorryAx` was reported. Source, artifact and audit-output hashes are in [native-audit.json](native-audit.json).

Compile the sources in the following order with the pinned Mathlib environment, placing compiled local modules on the Lean search path:

1. [SmoothedCoulombJets.lean](SmoothedCoulombJets.lean)
2. [RepulsionLimit.lean](RepulsionLimit.lean)
3. [RadialFourierIntegral.lean](RadialFourierIntegral.lean)
4. [TaggedEnergyEstimate.lean](TaggedEnergyEstimate.lean)

Then run the separate audit file(s): [ScottCutAudit.lean](ScottCutAudit.lean).
