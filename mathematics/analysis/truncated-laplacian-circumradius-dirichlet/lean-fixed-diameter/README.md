# Fixed-diameter minimum of the largest-Hessian principal eigenvalue

This supplement formalizes [Corollary 1](../proof.md#diameter-and-perimeter-minimization)
of the largest-Hessian paper, proof blob
`7b417d8e633e6b1881d3eeda5a1e64f272b89552`. It uses the exact published
[Theorem 1 provider](../lean-viscosity-circumradius/) at commit
`71d406a1e0d92d57c20b670c518d5efcc133dee1`,
subtree `0767f9106f144b0f9853af9ea71d35455633bbf9`.

For a nonempty bounded open convex domain of diameter D > 0 in a
nontrivial finite-dimensional real inner-product space of dimension N,
the principal eigenvalue is at least ((N+1)/(2N))π²/D². Equality holds
exactly when the closure contains the vertices of an affinely independent
regular N-simplex of side D. The bound is attained by the interior of the
convex hull of a constructed regular simplex.

In dimension two, the open Reuleaux triangle is the interior of the
intersection of the three closed disks of radius D centered at the
equilateral vertices. It has diameter and constant width D and attains the
bound. Conversely, any minimizer of constant width is such a Reuleaux
triangle, and these minimizers are congruent by an actual affine isometry.
Constant width is identified with the standard sum of opposite support
values of the compact closure. The six-cone argument derives the width
of the disk intersection; width is not assumed for that intersection.
There is no claim of uniqueness among all planar convex domains, and
this packet does not cover Corollary 2 or the critical Dirichlet theorem.

Use official Lean 4.24.0 and the provider's exact prepared locked dependencies:

```sh
LEAN_BIN=/absolute/path/to/lean bash verify.sh ../lean-viscosity-circumradius /absolute/path/to/.lake/packages
```

The verifier checks the mode and Git blob identity of all 25 public provider
files, compiles its 18 proof modules and the 15 supplement modules into
isolated temporary output, audits the six declarations, and checks the
locked dependency revisions and proof inputs before and after. Nothing
is downloaded and the dependency cache is not modified.
