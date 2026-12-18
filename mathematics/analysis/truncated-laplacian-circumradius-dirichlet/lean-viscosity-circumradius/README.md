# Generalized principal eigenvalue for the largest-Hessian operator

This supplement formalizes [Theorem 1](../proof.md#the-circumradius-formula),
proof blob `7b417d8e633e6b1881d3eeda5a1e64f272b89552` at public
`2f2516c63f35f0712387143924b834b28cfe3d33`.

For every nonempty bounded open convex set Ω in a nontrivial finite-dimensional
real inner-product space, the supremum of admissible parameters is
π²/(4R²), where R is the radius of the smallest closed ball containing the
closure of Ω. Admissibility means a finite positive lower semicontinuous
viscosity supersolution on Ω, with no boundary condition. The operator is
the negative largest eigenvalue of the Hessian of each local C² lower test:
the Hessian uses the second Fréchet derivative and the Riesz identification,
and the audit checks the maximizing eigenpair and its upper bound on all
eigenvalues.

The proof derives the minimum enclosing center, closed contact-hull balance,
and compact contraction into Ω. Its upper bound uses a transverse Gaussian
lower test, sine interpolation and concavity on the contracted set, without
assuming a scalar-ray inequality. Away from and at the center, the cosine
witness satisfies the full lower-test viscosity inequality. This supplement
does not formalize the diameter or perimeter minimization corollaries or
the critical zero-trace Dirichlet eigenfunction characterization (Theorem 2).

With official Lean 4.24.0 and prepared Mathlib plus dependencies at the
revisions in the included lock, run:

```sh
LEAN_BIN=/absolute/path/to/lean bash verify.sh /absolute/path/to/.lake/packages
```

The script builds the 18 local proof modules in fresh temporary output, runs
the three statement and axiom audits, and checks the frozen dependency
revisions and source bytes before and after. It does not download or modify
dependencies.
