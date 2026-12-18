# The eigenvalue equals the circumradius formula

This Lean supplement verifies [Theorem 1](../proof.md#the-circumradius-formula). For every nonempty bounded open convex set in a nonzero finite-dimensional real Hilbert space, `Circumradius.largest_hessian_principal_eigenvalue_eq_circumradius` proves that the supremum of parameters admitting a positive finite lower semicontinuous viscosity supersolution is π²/(4R²), where R is the minimum enclosing radius of the closure. No boundary condition is imposed. It constructs an enclosing center and the radial-cosine lower bound and derives the upper bound from the viscosity tests and the enclosing geometry, without assuming contact points.

`Circumradius.largest_hessian_condition_rayleigh_equivalent` identifies the directional lower-test condition with the largest Rayleigh value of the actual second Fréchet derivative on unit directions. This is not the Dirichlet eigenfunction characterization of Theorem 2 or either of the shape optimization corollaries.

## Replay

Use Lean 4.24.0 and official prepared dependencies matching the lock in the adjacent `lean/` package, then run:

```sh
LEAN_BIN=/absolute/path/to/lean bash verify-circumradius-formula.sh /absolute/path/to/.lake/packages
```

The recipe checks the pinned compiler, source, adjacent lock, and installed dependency revisions before and after a direct source check in a temporary directory and reports the two named axiom audits. It does not download dependencies or change the existing package.
