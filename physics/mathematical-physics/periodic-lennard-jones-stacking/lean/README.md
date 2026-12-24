# Cyclic defect accounting and coherent stacking inequality

Lean 4.24.0 · Mathlib f897ebcf72cd16f89ab4577d0c826cd14afaafc7

Formalizes wrapped finite-period ABC registry identities at lags two and three and the all-lag defect estimate, the literal untruncated triangular-plane coherent enthalpy, and the strict mixed-stack chord inequality with a positive margin.

The physical series and weighted tail summability, and positivity of the numerical margin, are hypotheses. The actual numerical certificate, arbitrary axial relaxation, localization, and full manuscript theorem are not formalized here.

This is a supporting formalization of a part of the [paper](../README.md), not a formalization of its entire proof.

## Verification

The 4 modules below compiled on native arm64 macOS on 23 December 2026. All 8 named `#print axioms` checks returned only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` was reported. The exact source, artifact, and audit-output hashes are in [native-audit.json](native-audit.json).

Compile the sources in the following order with the pinned Mathlib environment, placing compiled local modules on the Lean search path:

1. [LJActualRegistryLocalLags.lean](LJActualRegistryLocalLags.lean)
2. [LJActualPeriodDefectAccounting.lean](LJActualPeriodDefectAccounting.lean)
3. [LJActualUniformEnthalpy.lean](LJActualUniformEnthalpy.lean)
4. [LJActualCoherentDefectChord.lean](LJActualCoherentDefectChord.lean)
