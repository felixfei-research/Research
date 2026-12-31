[Research](../../../README.md) / [Quantum information](../README.md) · [All papers](../../../catalog/index.md)

# Multipartite polynomial separability obstruction and open missed-state neighborhoods

Felix Dongting Fei · December 17, 2026

**Concurrent work.** [Lluis Eriksson, AIRR v1](https://airr.science/papers/ARR-2026-30ZBNX9DRY8YW9BY/versions/v1/), Theorems 1–2, gives the same bipartite dichotomy and fixed finite necessary multi-copy witness obstruction. Our proof was publicly available by December 18, 2026, 00:39:57 UTC ([fixed version](https://github.com/felixfei-research/Research/blob/735eca52d3fca7bf2aca922e17e0525fa29aa1f5/physics/quantum-information/finite-polynomial-separability/proof.pdf)); the AIRR version record is dated December 18 at 13:16:16 UTC, not evidence of absolute earlier or later public priority. Additional scope here is the multipartite classification and open missed-state neighborhoods, including all fixed-cut separable interiors. The shared bipartite conclusion is not counted again as an independent first result.

For bipartite complex quantum states, full separability is characterized by one finite conjunction of weak polynomial inequalities in the state, with no auxiliary variables, exactly when `(m−1)(n−1) ≤ 2`. The characterization fails with three or more nontrivial factors. The same classification applies to homogeneous local-unitary invariant tests of the unnormalized cone.

In the negative dimensions, any given finite list of individually necessary tests misses open sets of strictly PPT states near any pure product state. In the multipartite setting the missed states can be interior to the separable set for every fixed bipartition. This does not rule out Boolean semialgebraic descriptions or countably many tests.

[Chen and Đoković, Conjectures 4 and 5](https://arxiv.org/pdf/1206.3775v4#page=3) · [**Paper**](proof.pdf) · [LaTeX](proof.tex) · [Markdown source](proof.md) · [BibTeX](citation.bib)

**Complete original four-part Lean formalization.** [Verified full-paper source and replay package](lean-full-paper/README.md), with final root [CDOriginalPaperMain.lean](lean-full-paper/CDOriginalPaperMain.lean). The earlier nine packages remain intact as historical components. The full proof now covers the entire finite-dimensional classification, the actual all-cut quantitative arc, the full-affine bipartite and multipartite open-ball and positive-volume error statements near every pure product state, and finite multi-copy and Boolean pass/fail obstructions. The 30 new modules are distinct from the 102 historical source occurrences rebuilt separately. The attribution above and paper itself are unchanged.

<a name="formalization"></a>
<details>
<summary>Historical scopes of earlier individual Lean packages</summary>

[Lean: ordinary bipartite classification](lean/) on the PSD trace-one promise, for both factor orders and including one-dimensional factors. [Lean: three-qubit obstruction](lean-multipartite/) on the Hermitian trace-one slice, with positive-definite and all-cut strict-PPT versions. [Lean: multipartite density obstruction](lean-multipartite/DENSITY-EXTENSION.md) for PSD trace-one states with at least three nontrivial finite factors. These results concern full separability; they do not establish the higher-system strict-PPT or fixed-cut refinements, open sets of missed states, or the homogeneous cone formulation.

[Lean: three-qubit all-fixed-cut obstruction (Part II)](lean-multipartite/ALL-CUT-EXTENSION.md) rules out a finite conjunction of weak polynomial tests for full separability even on positive-definite trace-one three-qubit states that are strictly PPT and separable across every fixed bipartition. This does not extend the promise to larger systems.

[Lean: general multipartite all-fixed-cut obstruction (Part II)](lean-multipartite/MULTIPARTITE-ALL-CUT.md) extends the strict-PPT and fixed-cut separability promise to arbitrary finite systems with at least three nontrivial factors. It rules out finite weak polynomial conjunctions for full separability on that promise, not the Part III open-ball result.

[Lean proof of the multipartite branch of Part III](lean-open-ball-multipartite/) gives a full trace-one open ball near any pure product state that passes all active tests strictly, has positive definite partial transposes, and lies inside every fixed-cut separable set but outside full separability. It does not cover the bipartite branch.

</details>

<!-- proof packages -->

## Lean

<details>
<summary>10 proof packages</summary>

- [Lean verification of the ordinary bipartite classification](lean/README.md)
- [Bipartite classification of finite polynomial separability tests](lean-bipartite-classification/README.md)
- [The negative bipartite dimension classification](lean-bipartite-negative-dimensions/README.md)
- [Bipartite polynomial obstructions in dimensions 2×4 and 3×3](lean-bipartite-obstruction/README.md)
- [Explicit polynomial tests in 2×2 and 2×3](lean-bipartite-ppt-tests/README.md)
- [Complete original four-part Chen–Đoković finite polynomial separability theorem](lean-full-paper/README.md)
- [Lean supplement: three-qubit separability obstruction](lean-multipartite/README.md)
- [The three multipartite obstructions](lean-multipartite-three-presentations/README.md)
- [Multipartite open-ball obstruction for finite polynomial separability tests](lean-open-ball-multipartite/README.md)
- [Finite Polynomial Tests for Separability: Part I Classification](lean-part-i-classification/README.md)

</details>

<!-- /proof packages -->
