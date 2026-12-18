# Bipartite polynomial obstructions in dimensions 2×4 and 3×3

This supplement formalizes Part I, Sections 2–4 of the [manuscript](../proof.md).
On the complex Hermitian positive semidefinite trace-one slice in either
bipartite dimension, no finite conjunction of real polynomial weak
inequalities in the real and imaginary matrix entries characterizes
separability. The Lean model defines separability as the convex hull of actual
normalized product projectors. Its density hypothesis is Mathlib matrix
positive semidefiniteness plus trace one. There is no symmetry or invariance
requirement on the testing polynomials.

The proof derives the seven-corner supporting face of the quartic sphere
moment body, constructs the ordered inside/outside perturbations, and proves
the finite-polynomial sign contradiction. The state transfer uses normalized
symmetric powers in the given two factors, weighted rank-one Hankel
classification, and equality of the physical separable slice with the actual
moment body. The seven-corner average is strictly positive on the embedded
five-dimensional support by a five-point Vandermonde calculation, giving
genuine physical density matrices for all sufficiently small final
perturbations.

This supplement is confined to the two bipartite endpoints above. It does not
formalize the low-dimensional PPT characterization, the manuscript's
multipartite extensions, or its separate three-qubit results.

With official Lean 4.24.0 and prepared Mathlib artifacts for the exact
revisions in `DEPENDENCIES.txt`, run

```sh
LEAN_BIN=/absolute/path/to/lean bash verify.sh /absolute/path/to/.lake/packages
```

The runner checks the source blobs and toolchain, builds serially into
disposable scratch without altering the supplied packages, and prints the
literal endpoint statements and their axiom checks.
