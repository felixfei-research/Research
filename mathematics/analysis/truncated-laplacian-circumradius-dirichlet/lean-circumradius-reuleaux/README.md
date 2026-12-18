# The planar Reuleaux diameter minimizer

This Lean supplement proves the planar constant-width clause of [Corollary 1](../proof.md#diameter-and-perimeter-minimization). The intersection of three closed disks of radius D > 0 around the vertices of an equilateral triangle of side D has constant width and diameter D. Its open interior attains the sharp fixed-diameter generalized largest-Hessian principal eigenvalue. Every constant-width planar minimizer is carried to this example by a surjective plane isometry.

It derives the exact width from the three disks and proves the uniqueness using the equilateral triangle from the checked equality characterization and separation of convex bodies. No uniqueness is asserted outside the constant-width class.

## Replay

Use Lean 4.24.0 and official prepared dependencies matching the lock in the adjacent `lean/` package, then run:

```sh
LEAN_BIN=/absolute/path/to/lean bash verify-circumradius-reuleaux.sh /absolute/path/to/.lake/packages
```

The verifier checks the pinned compiler, dependency revisions, and source bytes. It rebuilds the unchanged adjacent Lean modules and then this supplement in a temporary directory, and audits the named endpoints. It does not download dependencies or modify the repository.
