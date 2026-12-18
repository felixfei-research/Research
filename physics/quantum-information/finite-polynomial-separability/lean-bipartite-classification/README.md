# Bipartite classification of finite polynomial separability tests

For complex bipartite local dimensions m,n ≥ 1, the following three conditions
hold exactly when (m−1)(n−1) ≤ 2:

* A single finite conjunction of weak real polynomial inequalities
  characterizes separability on the entire Hermitian trace-one hyperplane.
* Such a conjunction characterizes separability on the density-matrix promise.
* A finite conjunction of homogeneous, local-unitary-invariant real
  polynomial weak inequalities characterizes the unnormalized separable cone
  on Hermitian matrices.

The Lean theorem in this supplement uses precisely the external sufficiency
direction of [M. Horodecki, P. Horodecki, and R. Horodecki, Theorem 3 and
Eq. (16)](https://arxiv.org/pdf/quant-ph/9605038#page=8) in dimensions 2×2 and
2×3: a density matrix whose second-factor partial transpose is positive
semidefinite is separable. These are explicit premises of the theorem.
The necessity direction and the actual finite real polynomials were verified
in the companion supplement. Here the swapped 3×2 case uses exact coordinate
renaming; a one-dimensional factor uses the spectral decomposition into a
genuine convex mixture of normalized product projectors. The unnormalized
cone proof uses trace normalization, with the zero case treated separately.
The tests are proved homogeneous as polynomials and invariant under actual
local unitary conjugation, using the conjugated second factor after partial
transposition.

This is the bipartite specialization of [Part I, §1 of the
manuscript](../proof.md). It does not make claims about arbitrary Boolean
combinations, multipartite systems, or a Lean proof of Peres–Horodecki
sufficiency itself.

With the locked prepared dependencies, run

```sh
LEAN_BIN=/absolute/path/to/lean bash verify.sh /path/to/.lake/packages ..
```

The second argument identifies the manuscript directory containing the three
companion supplements. Their exact published revisions and source blobs are
listed in `upstream-commits.txt` and `upstream-sources.txt`. The runner checks
them, builds the needed imports serially in disposable scratch, and prints
the exact statements and axiom checks.
