# Finite-mesh sign folding and canonical seam reflection

Lean 4.24.0 · Mathlib f897ebcf72cd16f89ab4577d0c826cd14afaafc7

Finite Ising sign moments and shifted-Mehler folding, canonical Taylor trace positivity, particle-hole seam ladders, complementary charge trace factorization, and finite paired seam-word spatial reflection.

The finite paired seam-word and canonical trace hypotheses are explicit. The passage to full continuous-time path probability, chessboard/thermodynamic limits and final dimerization theorem is outside this supplement.

This is a supporting formalization of a part of the [paper](../README.md), not a formalization of its entire proof.

## Verification

The 7 modules below compiled on native arm64 macOS on 24 December 2026. All 16 named `#print axioms` checks returned only standard axioms (subsets of `propext`, `Classical.choice`, and `Quot.sound`); no `sorryAx` was reported. Source, artifact and audit-output hashes are in [native-audit.json](native-audit.json).

Compile the sources in the following order with the pinned Mathlib environment, placing compiled local modules on the Lean search path:

1. [SSHPeierlsFiniteSpinMoments.lean](SSHPeierlsFiniteSpinMoments.lean)
2. [SSHPeierlsReplicaFold.lean](SSHPeierlsReplicaFold.lean)
3. [SSHPeierlsActualMehlerFold.lean](SSHPeierlsActualMehlerFold.lean)
4. [SSHPeierlsCanonicalTaylorFolding.lean](SSHPeierlsCanonicalTaylorFolding.lean)
5. [SSHPeierlsCanonicalSeamTrace.lean](SSHPeierlsCanonicalSeamTrace.lean)
6. [SSHPeierlsActualSeamLadders.lean](SSHPeierlsActualSeamLadders.lean)
7. [SSHPeierlsActualFiniteSeamReflection.lean](SSHPeierlsActualFiniteSeamReflection.lean)
