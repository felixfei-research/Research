# Two-copy winding histories and finite Dyson coefficients

Lean 4.24.0 · Mathlib f897ebcf72cd16f89ab4577d0c826cd14afaafc7

Truncated two-copy pair-creation and annihilation form bounds, factorization of common labelled history path weights, measure-preserving chronological interleavings and collision nullity, two-channel waiting durations and exact finite-order Dyson coefficients.

The actual Fock operator trace identity, all-order integrability, Hilbert–Schmidt cutoff convergence, Perron–Jentzsch argument and extreme winding conclusion are outside this supplement.

This is a supporting formalization of a part of the [paper](../README.md), not a formalization of its entire proof.

## Verification

The 5 modules below compiled on native arm64 macOS on 24 December 2026. All 52 named `#print axioms` checks returned only standard axioms (subsets of `propext`, `Classical.choice`, and `Quot.sound`); no `sorryAx` was reported. Source, artifact and audit-output hashes are in [native-audit.json](native-audit.json).

Compile the sources in the following order with the pinned Mathlib environment, placing compiled local modules on the Lean search path:

1. [TruncatedPairCreationForm.lean](TruncatedPairCreationForm.lean)
2. [CommonHistoryTwoCopies.lean](CommonHistoryTwoCopies.lean)
3. [ChronologicalInterleaving.lean](ChronologicalInterleaving.lean)
4. [ActualDysonCoefficients.lean](ActualDysonCoefficients.lean)
5. [PhysicalTwoChannelTimes.lean](PhysicalTwoChannelTimes.lean)

Then run the separate audit file(s): [WindingActualAudit.lean](WindingActualAudit.lean).
