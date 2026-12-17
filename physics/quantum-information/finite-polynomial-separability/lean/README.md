# Lean verification: supporting quartic and finite sign obstruction

This supplement formalizes two central steps of Part I, not the quantum separability classification.

- `supportingQuartic_nonneg` proves that the exact quartic in (6) is nonnegative on the entire sphere for every real \(t\ge1\), using its factorization (7). The statement includes the endpoint \(t=1\).
- `finite_parity_obstruction` proves the finite-family contradiction in §4 once the leading one-variable coefficients have been identified. It uses only the signs at parameters where all these coefficients are nonzero, and `avoid_all_roots` proves that the necessary parameters can be chosen. The ordered coefficient extraction itself, its realization on the seven-point moment slice, and the separability and PPT embeddings are not formalized here.

| Principal paper endpoint | Lean coverage here |
| --- | --- |
| Bipartite finite-conjunction classification | Partial: two obstruction ingredients; moment slice, ordered coefficient extraction, physical-state embedding, and positive classification cases not proved. |
| Multipartite obstruction with at least three nontrivial factors | Not formalized. |
| Fixed-list open misses among strictly PPT states near every pure product state, including the multipartite fixed-cut interior variant | Not formalized. |
| Homogeneous local-unitary invariant polynomial tests on the unnormalized cone | Not formalized. |

Run `bash verify.sh` with the supplied Lean 4.24.0 and Mathlib lockfiles. The script checks the pinned dependency revisions, builds the supplement, prints the defining formulas and complete theorem types, and checks the transitive kernel axioms. Use `bash verify.sh --offline` if the pinned dependencies and compiled cache are already available.
