# Hausdorff limits of fixed-perimeter minimizing sequences

This Lean supplement verifies the Hausdorff-limit assertion in the proof of [Corollary 2](../proof.md#diameter-and-perimeter-minimization). Let nonempty bounded open convex plane domains have the same Cauchy perimeter P > 0, with generalized largest-Hessian principal eigenvalues tending to the sharp infimum. For any sequence of translations, every nonempty compact Hausdorff limit of the translated closures is a segment of length P/2. The result does not assume that the limit is convex or has empty interior.

The proof derives Hausdorff continuity of the Cauchy perimeter and minimum enclosing radius, proves convexity of the limit, and uses the strict inequality for bodies with interior to force a segment. It does not assert that an unnormalized sequence has a Hausdorff limit.

## Replay

Use Lean 4.24.0 and official prepared dependencies matching the lock in the adjacent `lean/` package, then run:

```sh
LEAN_BIN=/absolute/path/to/lean bash verify-circumradius-hausdorff.sh /absolute/path/to/.lake/packages
```

The verifier checks the pinned compiler, dependency revisions, and source bytes. It rebuilds the unchanged adjacent Lean modules and this supplement in a temporary directory, and audits the named endpoints. It does not download dependencies or modify the repository.
