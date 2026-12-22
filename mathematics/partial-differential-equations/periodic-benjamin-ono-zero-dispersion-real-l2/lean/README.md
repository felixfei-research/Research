# Periodic Benjamin–Ono: finite weak shift words in Lean 4

This package checks the finite-word argument in Sections 2 and 3 of the [paper](../periodic-benjamin-ono-zero-dispersion-real-l2.pdf). It assumes the common weak limit for single propagators and the exact scalar rank-one Duhamel identity. It proves that the two regulator families then have the same finite weak shift-word limits, including the repeated words in positive Fourier modes and norm-varying inputs.

This is not a formalization of the full zero-dispersion PDE theorem. The package does not establish the physical resolvent limit or derive the Duhamel premise for the unbounded operators.

- [Lean source](BOFiniteWordWeakLimit.lean)
- [Verification and axiom audits](verification.json)

To replay, use Lean **4.24.0** and a built [Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7). In that checkout, run:

```sh
lake env lean /absolute/path/to/BOFiniteWordWeakLimit.lean
```
