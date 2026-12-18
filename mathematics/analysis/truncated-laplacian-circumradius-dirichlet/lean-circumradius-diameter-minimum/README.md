# Sharp diameter minimum and regular-simplex equality

This Lean supplement verifies the fixed-diameter minimum and the regular-simplex equality characterization in [Corollary 1](../proof.md#diameter-and-perimeter-minimization). In every nonzero finite-dimensional real Hilbert space of dimension n, a nonempty bounded open convex domain of diameter D > 0 has generalized largest-Hessian principal eigenvalue at least (n+1)π²/(2nD²). Equality holds exactly when its closure contains n+1 vertices of mutual distance D. The interior of an explicitly constructed regular simplex attains the minimum for every D > 0.

The proof uses positive enclosing-ball contact weights with a dimension bound, a weighted squared-distance identity with exact equality conditions, and the checked viscosity eigenvalue formula. The special planar constant-width classification and the perimeter minimum of Corollary 2 are not formalized in this supplement.

## Replay

Use Lean 4.24.0 and official prepared dependencies matching the lock in the adjacent `lean/` package, then run:

```sh
LEAN_BIN=/absolute/path/to/lean bash verify-circumradius-diameter-minimum.sh /absolute/path/to/.lake/packages
```

The verifier checks the pinned compiler, dependency revisions, and source bytes. It builds the unchanged eigenvalue formula and Dirichlet necessity modules before the diameter minimum supplement, in a temporary directory. It does not download dependencies or modify the repository.
