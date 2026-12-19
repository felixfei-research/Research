# The nested residual tower corollary for nonorientable orbifold covers

Formalization of the named corollary in [Part I of the original manuscript](https://github.com/felixfei-research/Research/blob/bc62db1fc977ca1664399899c4302372460aaeaa/mathematics/geometry/regular-nonorientable-orbifold-covers/proof.md). A compatible literal tower has strictly descending finite-index normal kernels, every kernel contains a reverser and is torsion-free, trivial intersection and systoles growing at least linearly in the stage. The exact quotient is a finite product of distinct Mathlib prime-field PSL(2) groups, with p represented by the positive integer p = k+1 in the definitions.

The independent geometric interfaces are the ordinary finite-order fixed point and compact quotient geodesic facts, the closed geodesic lift and regular nonorientable quotient correspondence. OnePrimeInput takes the separate Part I arbitrarily large one-prime quotient construction with positive-subgroup surjectivity and specified displacement avoidance. It does not purport to reprove the split-prime specialization or construct the hyperbolic model. In the recursive proof each new simple factor may be chosen larger than the entire previous finite product. This does not assume any product surjectivity, nestedness, residualness or systolic conclusion. This is a distinct corollary, not full Part I or Part II.

## Reproduction

Use the pinned Lean compiler and the prepared package revisions in lake-manifest.json. Verify the source hashes using SHA256SUMS, then compile TowerProduct, TowerPhysical, TowerNested, and TowerMain in that order, with the prepared package libraries and the new module outputs on LEAN_PATH. TowerMain prints the axiom dependencies of actual_partI_residual_nonorientable_tower.
