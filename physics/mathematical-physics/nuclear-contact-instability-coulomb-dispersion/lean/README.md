# Uniform reference calibration and noisy inverse lower bound

Lean 4.24.0 · Mathlib f897ebcf72cd16f89ab4577d0c826cd14afaafc7

Formalizes the collinear cycle geometry, tensor-trace bound with the order-independent factor 5/3, positive all-hydrogen reference normalization, and the two-input indistinguishability/minimax lower bound on the infinite noise-calibrated array.

The physical Coulomb ground-energy extraction, true response-tensor approximation and nuclear-contact convergence are explicit upstream inputs or outside this package. It does not establish the complete manuscript theorem or exact-data uniqueness.

This is a supporting formalization of a part of the [paper](../README.md), not a formalization of its entire proof.

## Verification

The 3 modules below compiled on native arm64 macOS on 23 December 2026. All 6 named `#print axioms` checks returned only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` was reported. The exact source, artifact, and audit-output hashes are in [native-audit.json](native-audit.json).

Compile the sources in the following order with the pinned Mathlib environment, placing compiled local modules on the Lean search path:

1. [NuclearContactActualCollinearGeometry.lean](NuclearContactActualCollinearGeometry.lean)
2. [NuclearContactActualFrequencyCalibration.lean](NuclearContactActualFrequencyCalibration.lean)
3. [NuclearContactActualInfiniteArrayMinimax.lean](NuclearContactActualInfiniteArrayMinimax.lean)
