# Sharp fixed-perimeter infimum and nonattainment

This Lean supplement proves the sharp infimum and nonattainment in [Corollary 2](../proof.md#diameter-and-perimeter-minimization) for nonempty bounded open convex domains in the plane. Using the Cauchy width integral as the convex perimeter, a domain of perimeter P > 0 has generalized largest-Hessian principal eigenvalue strictly larger than 4π²/P². The infimum equals that number: the proof constructs open axis-aligned rectangles of perimeter P and verifies the limit as their short side goes to zero.

The proof derives the strict perimeter–circumradius comparison from actual enclosing-ball contacts and an integrated projection inequality. It does not formalize the equivalent boundary-length representation of convex perimeter or the auxiliary description of all Hausdorff limits of minimizing sequences.

## Replay

Use Lean 4.24.0 and official prepared dependencies matching the lock in the adjacent `lean/` package, then run:

```sh
LEAN_BIN=/absolute/path/to/lean bash verify-circumradius-perimeter.sh /absolute/path/to/.lake/packages
```

The verifier checks the pinned compiler, dependency revisions, and source bytes. It builds the unchanged formula, Dirichlet necessity, and diameter modules and then the perimeter supplement in a temporary directory, and audits the named endpoints. It does not download dependencies or modify the repository.
