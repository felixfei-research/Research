# Finite fractional cut and marginal repair

This Lean development checks the finite analogue of the single-cut marginal correction in [the nodal remainder manuscript](https://github.com/felixfei-research/Research/blob/5a689bacb1148b3bd28f4ee31831124a54e778ba/physics/mathematical-physics/coulomb-zero-point-nodal-remainder-counterexample/proof.md), section “Exact single-cut surgery and density of compact cores” (proof blob `5086256574d78b66aedc5f4a86654212f4eb854f`).

Starting from a nonnegative matrix with equal row and column marginals and a fractional cut, the proofs derive equal cross-tail deficit masses, correct each retained side by a normalized rank-one product, and verify both prescribed side marginals, including the zero-mass branch. The repaired matrices sum to the original **at the level of row and column marginals**, not entrywise. Infinite flux, density of compact cores, energy estimates and the Coulomb remainder are outside the scope.

With the pinned toolchain, run `lake exe cache get`, then `bash verify.sh`.
