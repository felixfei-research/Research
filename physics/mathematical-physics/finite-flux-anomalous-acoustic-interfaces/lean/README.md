# Conservative R2 collision spectrum and positive Schur correction

Lean 4.24.0 · Mathlib f897ebcf72cd16f89ab4577d0c826cd14afaafc7

Formalizes the actual trigonometric collision moments, transition-kernel row mean, nonconstant mode with eigenvalue 10−6√3, and geometric-series inverse and positive Schur correction in the sign-averaged projected two-mode equations.

The projected endpoint positivity, block norm, adjoint and renewal inputs are explicit hypotheses. No full L² operator construction, stochastic microscopic realization, Mosco limit, time-convergence theorem or directionwise self-adjointness is claimed.

This is a supporting formalization of a part of the [paper](../README.md), not a formalization of its entire proof.

## Verification

The 3 modules below compiled on native arm64 macOS on 23 December 2026. All 8 named `#print axioms` checks returned only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` was reported. The exact source, artifact, and audit-output hashes are in [native-audit.json](native-audit.json).

Compile the sources in the following order with the pinned Mathlib environment, placing compiled local modules on the Lean search path:

1. [AcousticR2LiteralCircleMoments.lean](AcousticR2LiteralCircleMoments.lean)
2. [AcousticR2ActualCollisionSpectrum.lean](AcousticR2ActualCollisionSpectrum.lean)
3. [AcousticR2ActualPositiveSchur.lean](AcousticR2ActualPositiveSchur.lean)
