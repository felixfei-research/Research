# Periodic Benjamin–Ono: finite weak shift words in Lean 4

This package checks the finite-word argument in Sections 2 and 3 of the [paper](../periodic-benjamin-ono-zero-dispersion-real-l2.pdf). It assumes the common weak limit for single propagators and the exact scalar rank-one Duhamel identity. It proves that the two regulator families then have the same finite weak shift-word limits, including the repeated words in positive Fourier modes and norm-varying inputs.

This is not a formalization of the full zero-dispersion PDE theorem. The package does not establish the physical resolvent limit or derive the Duhamel premise for the unbounded operators.

- [Lean source](BOFiniteWordWeakLimit.lean)
- [Verification and axiom audits](verification.json)

To replay, use Lean **4.24.0** and a built [Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7). In that checkout, run:

```sh
lake env lean /absolute/path/to/BOFiniteWordWeakLimit.lean
```

## Actual resolvent Schur inversion, interior Hardy kernel diagonal and spectral measure estimates (R1)

Six new author-native proof sources with 29 distinct named standard-axiom checks passed independent mathematical/source/evidence inspection (not an independent compiler replay). In the original Lemma 1, the actual common-domain Schur inverse gives Eq. (5) from the linear inverse equations; the second-resolvent identity controls the perturbation, and weak scalar pairings pass the rank-one term without a product of weak limits. The normalized geometric Hardy vector exists by absolute summability and its exact shift decomposition gives Eq. (6) and the uniform **interior** column-product bound. The literal complex Cauchy transform of a probability spectral measure with bounded second moment gives the strictly positive imaginary lower bound, nonzero limiting denominator and Eq. (3) high-imaginary error by actual integrals. The physical Hardy differential/Toeplitz realizations and compressed inverse/domain, spectral representation, weak normal-family extraction and Hardy boundary/logarithmic arguments remain outside this increment. It is not the whole Lemma 1 or PDE theorem. Original finite-word source and manuscript unchanged.

Replay `BUILD-ORDER-ACTUAL-REGULATOR-SCHUR-HARDY-SPECTRAL-R1.txt`; exact audit evidence `native-audit-actual-regulator-schur-hardy-spectral-R1.json` and `SHA256SUMS-R1`.
