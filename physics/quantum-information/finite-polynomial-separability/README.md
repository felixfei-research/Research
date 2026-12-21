# Exact classification of finite polynomial tests of quantum separability

Felix Dongting Fei · December 17, 2026

For bipartite complex quantum states, full separability is characterized by one finite conjunction of weak polynomial inequalities in the state, with no auxiliary variables, exactly when `(m−1)(n−1) ≤ 2`. The characterization fails with three or more nontrivial factors. The same classification applies to homogeneous local-unitary invariant tests of the unnormalized cone.

In the negative dimensions, any given finite list of individually necessary tests misses open sets of strictly PPT states near any pure product state. In the multipartite setting the missed states can be interior to the separable set for every fixed bipartition. This does not rule out Boolean semialgebraic descriptions or countably many tests.

[Chen and Đoković, Conjectures 4 and 5](https://arxiv.org/pdf/1206.3775v4#page=3) · [Paper (PDF)](proof.pdf) · [LaTeX source](proof.tex) · [Markdown source](proof.md) · [BibTeX](citation.bib)

## Formalization

[Lean: ordinary bipartite classification](lean/) on the PSD trace-one promise, for both factor orders and including one-dimensional factors. [Lean: three-qubit obstruction](lean-multipartite/) on the Hermitian trace-one slice, with positive-definite and all-cut strict-PPT versions. [Lean: multipartite density obstruction](lean-multipartite/DENSITY-EXTENSION.md) for PSD trace-one states with at least three nontrivial finite factors. These results concern full separability; they do not establish the higher-system strict-PPT or fixed-cut refinements, open sets of missed states, or the homogeneous cone formulation.

[Lean: three-qubit all-fixed-cut obstruction (Part II)](lean-multipartite/ALL-CUT-EXTENSION.md) rules out a finite conjunction of weak polynomial tests for full separability even on positive-definite trace-one three-qubit states that are strictly PPT and separable across every fixed bipartition. This does not extend the promise to larger systems.

[Lean: general multipartite all-fixed-cut obstruction (Part II)](lean-multipartite/MULTIPARTITE-ALL-CUT.md) extends the strict-PPT and fixed-cut separability promise to arbitrary finite systems with at least three nontrivial factors. It rules out finite weak polynomial conjunctions for full separability on that promise, not the Part III open-ball result.

[Lean proof of the multipartite branch of Part III](lean-open-ball-multipartite/) gives a full trace-one open ball near any pure product state that passes all active tests strictly, has positive definite partial transposes, and lies inside every fixed-cut separable set but outside full separability. It does not cover the bipartite branch.
