# Boundary-center obstruction at the critical value

This supplement formalizes the necessity assertion in [Theorem 2](../proof.md#positive-critical-dirichlet-eigenfunctions)
of the largest-Hessian paper, proof blob `7b417d8e633e6b1881d3eeda5a1e64f272b89552`.
It extends the exact [Theorem 1 provider](../lean-viscosity-circumradius/)
at public commit `71d406a1e0d92d57c20b670c518d5efcc133dee1`,
subtree `0767f9106f144b0f9853af9ea71d35455633bbf9`.

For a nonempty bounded open convex domain in a nontrivial finite-dimensional
real inner-product space, suppose a minimizing enclosing-ball center is on
the boundary. Any finite positive lower semicontinuous viscosity supersolution
at the critical parameter π²/(4R²) that is continuous at this center relative
to the closure cannot have zero value there. The proof derives the
supergradient, critical contact-ray slope, scalar cotangent bound, closed
contact-hull comparison, and continuous-trace contradiction. It does not
formalize interior-center Dirichlet existence or the sufficiency direction
of Theorem 2.

Use official Lean 4.24.0 and the prepared, exactly locked dependencies from
the provider. Pass the provider directory and the prepared package directory:

```sh
LEAN_BIN=/absolute/path/to/lean bash verify.sh ../lean-viscosity-circumradius /absolute/path/to/.lake/packages
```

The verifier checks all 25 files of the exact public provider against
`PROVIDER.tsv`, builds that source closure and the four new proof sources
from scratch in isolated temporary output, audits the boundary theorem, and
checks input hashes and dependency pins before and after. No packages are
downloaded or modified.
