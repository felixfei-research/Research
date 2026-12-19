# Quadratic cell cost and variational coefficient

This Lean supplement to [Part I, equations (1) and (3)](../proof.md) evaluates the quadratic cell cost and the resulting Gaussian variational minimum, at every lattice rank, including zero.

- `WQuad.actual_rank_quadratic_cell` proves that the cell infimum at mean (v) equals (|v|^2+c_Lambda^{-1}int_{mathcal V}|z|^2,dz). It constructs the canonical fundamental cell and the normalized, translation-invariant phase measure, and exhibits an attaining law. `WQuad.cell_law_of_finite_second` explains why the vector-integrability field is automatic.
- `WassersteinHermite.original_all_rank_quadratic_minimum` proves an attained minimum of (|K|_{m HS}^2/18+c_Lambda^{-1}int_{mathcal V}|z|^2,dz) under the paper's compact-smooth-test Gaussian divergence equation. It reuses the Gaussian weak source and optimizer in [the Hermite supplement](../lean-hermite-equality/README.md). The second and fourth standard Gaussian coordinate moments (Isserlis' formula) and their finite integrability are explicit named inputs; the centered covariance, tensor contraction and coefficient (1/18) are derived.

The lattice is expressed by an integral span of a basis of its real subspace; the lattice and quotient have their usual closed/countable and Hausdorff/Borel hypotheses. The reference measure in the subspace is a nonzero, reflection-invariant Haar measure, such as Euclidean volume. The variance term is normalized by the mass of the cell and does not depend on scaling that reference measure. There is no positive rank requirement; the empty basis gives the rank-zero case.

This is the variational evaluation on the right-hand side, not the central-limit convergence or the transport asymptotic in equation (2).

Run `./verify.sh /path/to/prepared/.lake/packages` with Lean 4.24.0 and the pinned Mathlib package cache. If this directory is detached from the manuscript, pass the manuscript directory as the second argument. The verifier checks source and provider hashes, rebuilds into a fresh directory, and prints theorem statements and axiom dependencies.
