# Positive residues of the observed memory symbol

`MZResidue.actual_memory_positive_residue` formalizes the local positive-residue conclusion of [Theorem 5, §6.1](https://github.com/felixfei-research/Research/blob/f29eefa2959f0ff94a4ca611d45a7cf0b7c6fdab/physics/mathematical-physics/mori-zwanzig-observed-history/proof.md#61-exact-memory-and-positive-residues).

The inputs are a strongly continuous contraction semigroup, a finite-dimensional isometric observation, exponential decay of the compressed entries, and a singular response at an imaginary-axis point. The proof constructs the response by the Laplace integral, derives right-half-plane invertibility and inverse positivity, and verifies that the local memory symbol has a simple pole with a nonzero positive semidefinite residue. The residue range equals the kernel of the response at that point. The residue is independent of the constant drift term. No domain assumption on the observed vectors is needed.

This supplement does not verify global pole counting, Laplace inversion, or the time-domain cutoff and approximation claims of Theorem 5.

Run `lake build` using the pinned toolchain and Mathlib revision. The default target `Verify` audits the principal theorem and four dependencies. A portable native replay, given a fully built cache for the pinned Mathlib checkout, is `lake env bash verify.sh`.
