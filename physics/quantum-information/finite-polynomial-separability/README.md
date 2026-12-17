# When finite polynomial inequalities characterize quantum separability

Felix Dongting Fei · December 17, 2026

For bipartite complex quantum states, full separability is characterized by one finite conjunction of weak polynomial inequalities in the state, with no auxiliary variables, exactly when `(m−1)(n−1) ≤ 2`. The characterization fails with three or more nontrivial factors. The same classification applies to homogeneous local-unitary invariant tests of the unnormalized cone.

In the negative dimensions, any given finite list of individually necessary tests misses open sets of strictly PPT states near any pure product state. In the multipartite setting the missed states can be interior to the separable set for every fixed bipartition. This does not rule out Boolean semialgebraic descriptions or countably many tests.

[Chen and Đoković, Conjectures 4 and 5](https://arxiv.org/pdf/1206.3775v4#page=3) · [Paper (PDF)](proof.pdf) · [LaTeX source](proof.tex) · [Markdown source](proof.md) · [BibTeX](citation.bib)

[Lean verification](lean/) proves the bipartite classification on the density-matrix promise, for both factor orders and including one-dimensional factors. It does not certify the multipartite obstruction, the open strictly PPT misses, or the separate homogeneous local-unitary invariant cone version.
