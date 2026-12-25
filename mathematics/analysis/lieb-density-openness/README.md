[Research](../../../README.md) / [Analysis](../README.md) · [All papers](../../../catalog/index.md)

# Lieb’s 1983 question: continuous fermionic density lifting

Felix Dongting Fei

Theorem 1 resolves the many-fermion case of [Lieb (1983), Question 2](https://doi.org/10.1002/qua.560240302). For $N\ge 2$ and fixed finite spin multiplicity, the square-root density map on normalized antisymmetric wave functions admits a lift jointly continuous in the initial state and target square-root density in the strong $H^1$ topologies. The lift fixes every state whose density already agrees with the target. Corollary 2 identifies the map as a Hurewicz fibration with contractible fibers.

[Bindini and De Pascale](https://doi.org/10.1007/s00205-026-02207-2) established earlier lifting results for bosons and introduced the remove-and-replace procedure in that setting. The fermionic construction repairs the residual density in a single equal-spin component near the full particle diagonal, preserving the original spin space.

[**Paper**](lieb-density-openness.pdf) · [alphaXiv v3](https://www.alphaxiv.org/abs/2612.fermionic-density-lifting-wave-functionsv3.pdf) · [LaTeX](lieb-density-openness.tex) · [BibTeX citation](citation.bib)

Companion paper on [continuity of the ground-state functionals](../../../physics/mathematical-physics/spinless-fermionic-density-lifting/README.md).

<!-- proof packages -->

## Lean

The proof repairs the density given a filler with the required properties. Construction of the Sobolev filler and joint continuity remain in the paper.

[Finite-spin sewing and exact density repair](lean/README.md)

<!-- /proof packages -->
