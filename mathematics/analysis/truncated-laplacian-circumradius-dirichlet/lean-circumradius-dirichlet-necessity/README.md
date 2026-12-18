# Necessity in the critical Dirichlet characterization

This Lean supplement proves the necessity direction of [Theorem 2](../proof.md#positive-critical-dirichlet-eigenfunctions) for nonempty bounded open convex domains in nonzero finite-dimensional real Hilbert spaces. At a minimizing enclosing-ball center on the boundary, no positive lower-semicontinuous critical viscosity supersolution can have continuous zero trace at that center. Consequently, a positive critical viscosity supersolution with continuous zero boundary data requires an interior enclosing-ball center.

The proof uses actual directional lower tests, balanced finite ball contacts, one-dimensional harmonic comparison on interior segments, and weighted convexity of the cotangent comparison near the critical radius. The sufficiency direction (existence for interior centers) is not formalized here.

## Replay

Use Lean 4.24.0 and official prepared dependencies matching the lock in the adjacent `lean/` package, then run:

```sh
LEAN_BIN=/absolute/path/to/lean bash verify-circumradius-dirichlet-necessity.sh /absolute/path/to/.lake/packages
```

The verifier checks the pinned compiler and dependencies and builds exactly the unchanged Theorem 1 module and this supplement in a temporary directory. It audits both named Theorem 2 necessity statements. It does not download dependencies or write to the repository.
