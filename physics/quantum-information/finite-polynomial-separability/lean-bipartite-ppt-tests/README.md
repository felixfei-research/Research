# Explicit polynomial tests in 2×2 and 2×3

The supplement constructs actual finite lists of real polynomials for
Part I, §5 of [the manuscript](../proof.md). On a complex Hermitian
trace-one matrix, simultaneous weak nonnegativity of the listed polynomials
is equivalent to positivity of the matrix and of its partial transpose.
The polynomial is constructed from the real part of each nonleading
coefficient of the characteristic polynomial of the negative matrix.
Lean checks coefficient evaluation in the real and imaginary entry coordinates,
proves the spectral coefficient criterion, and proves directly that
normalised separable states have positive semidefinite partial transposes.

For local dimensions 2×2 and 2×3 in the displayed order, Lean derives the
separability characterization on the whole Hermitian trace-one hyperplane
using precisely the external sufficiency direction in
[M. Horodecki, P. Horodecki, and R. Horodecki, Theorem 3](https://arxiv.org/pdf/quant-ph/9605038#page=8):
a density matrix in these dimensions with positive semidefinite partial
transpose is separable. This implication is an explicit premise of the
Lean result. The construction and the necessity direction are proved in
Lean, independently of that premise. This supplement does not assert the
reverse size order, multipartite claims, or the homogeneous invariant cone
formulation.

With the locked prepared dependencies, run:

```sh
LEAN_BIN=/absolute/path/to/lean bash verify.sh /path/to/.lake/packages ../lean-bipartite-obstruction
```

The exact companion source provider is public commit
`fd3d197dd1547083012f8665062a933e572f7068`; its 34 Lean source blobs are
recorded in `base-source-blobs.txt`. The runner checks those bytes, then
builds the companion imports and this supplement serially in disposable
scratch.
