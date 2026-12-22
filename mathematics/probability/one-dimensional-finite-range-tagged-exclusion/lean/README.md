# Tagged exclusion: finite-rank flux and current in Lean 4

This package checks the deterministic identities used in Sections 2, 3, and 6 of the [paper](../one-dimensional-finite-range-tagged-exclusion.pdf). It does not formalize the stochastic Brownian limit or the covariance theorem.

The source checks the left and right overtaking permutations, the signed finite-event divergence of the rank flux, and the current and centered height at the marked site for finite legal jump histories. The tag changes its site only when it makes the physical jump.

- [Lean source](TaggedFiniteRangeRankFlux.lean)
- [Verification and axiom audits](verification.json)

To replay, use Lean **4.24.0** and a built [Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7). In that checkout, run:

```sh
lake env lean /absolute/path/to/TaggedFiniteRangeRankFlux.lean
```
