# Lean verification of the bipartite obstruction

The main formal theorem is `ChenDokovic.bipartite_hasNoFiniteSeparableTests24`. For every pair of dimensions `m`, `n` with `2 < (m−1)(n−1)`, no finite conjunction of weak polynomial inequalities in the real and imaginary entries of a complex density matrix characterizes separability. The input promise in Lean is positive semidefiniteness and trace one. Separability is the convex hull of unit product projectors. The proof treats both factor orders, using the physical (2 × 4) and (3 × 3) obstructions and explicit embeddings in larger dimensions.

| Result in the paper | Coverage in this project |
| --- | --- |
| Bipartite classification, negative dimensions | Proved end to end for the density-matrix promise. |
| Bipartite classification, positive dimensions | Not part of this project. The (2 × 2) and (2 × 3) Peres–Horodecki sufficiency theorem is not formalized here. |
| Multipartite obstruction | Not formalized here. |
| Open sets of missed strictly PPT states near pure product states | Not formalized here. |
| Homogeneous local-unitary invariant cone formulation | Not separately formalized here. |

The earlier supporting-quartic and parity proofs are retained in [SupportingQuartic.lean](SupportingQuartic.lean).

## Reproduce

Run `bash verify.sh` from a clean copy of this directory with Lean 4.24.0. It verifies the lock, uses the official Mathlib cache for the pinned dependencies, rebuilds the local Lean modules and prints the exact statement and the kernel axiom audit. It requires Git, Python 3 and network access for dependencies. The verified main theorem uses only Lean’s standard `propext`, `Classical.choice`, and `Quot.sound`. See [StatementAudit.lean](StatementAudit.lean) and [the main source](ChenDokovicReplay.lean).
