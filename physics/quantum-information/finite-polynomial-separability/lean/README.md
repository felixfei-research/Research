# Lean verification of the ordinary bipartite classification

`ChenDokovic.hasFiniteSeparableTests_bipartite_iff24` proves that for all positive dimensions \(m,n\), one finite conjunction of weak polynomial inequalities in the real and imaginary entries of a complex density matrix characterizes bipartite separability exactly when \((m-1)(n-1)\le 2\). There are no auxiliary variables. The input promise is positive semidefiniteness and trace one; separability is the convex hull of unit product projectors.

The positive proof includes the Peres–Horodecki sufficiency theorem for \(2\times 2\) and \(2\times 3\), its exact trace-one convex-hull correspondence and finite real tests from characteristic-polynomial coefficients of the negative partial transpose. It handles both factor orders and the one-dimensional cases. The previously verified negative proof remains unchanged.

| Result | Coverage |
| --- | --- |
| Bipartite classification on the density-matrix promise | Proved end to end, both directions. |
| Multipartite obstruction and fixed-cut refinement | Not formalized here. |
| Open sets of missed strictly PPT states near every pure product state | Not formalized here. |
| Separate trace-hyperplane formulation without a PSD promise and homogeneous local-unitary invariant cone formulation | Not separately formalized here. |

## Reproduce

From a clean copy of this directory, run `bash verify.sh` with Lean 4.24.0. It checks the dependency lock, uses the official Mathlib cache for pinned dependencies, rebuilds the local modules and prints the exact statements and axiom audits. Git, Python 3, and network access for dependencies are required. The verified main theorem uses only Lean's standard `propext`, `Classical.choice`, and `Quot.sound`.

- [Statement and axiom audit](StatementAudit.lean)
- [Positive and unified finite-test classification](PPTPositiveFiniteTests24.lean)
- [Exact density and convex-hull correspondence](PPTDensityFullBridge24.lean)
- [Raw low-dimensional PPT proof](PPTLowDimFull24.lean)
- [Previously verified negative proof](ChenDokovicReplay.lean)
