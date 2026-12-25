[Research](../../../README.md) / [Analysis](../README.md) · [All papers](../../../catalog/index.md)

# Lieb’s 1983 question: continuous fermionic density lifting

Felix Dongting Fei

For every fixed $N\ge2$ and finite spin multiplicity, the strong Sobolev square-root density map on normalized antisymmetric wave functions admits a jointly continuous lift from any prescribed starting wave function. The lift fixes a wave function when its density is unchanged. The map is a Hurewicz fibration with contractible fibers. See Theorem 1 and Corollary 2.

The construction repairs the missing density in a single equal-spin component near the particle diagonal. It keeps the original spin space.

Theorem 1 resolves the many-fermion case of [Lieb (1983), Question 2](https://doi.org/10.1002/qua.560240302). [Bindini and De Pascale](https://doi.org/10.1007/s00205-026-02207-2) established the earlier bosonic lifting results and introduced the remove-and-replace procedure in that setting.

[**Paper**](lieb-density-openness.pdf) · [alphaXiv v2](https://www.alphaxiv.org/abs/2612.fermionic-density-lifting-wave-functionsv2.pdf) · [LaTeX](lieb-density-openness.tex) · [BibTeX citation](citation.bib)

Companion paper on [continuity of the ground-state functionals](../../../physics/mathematical-physics/spinless-fermionic-density-lifting/README.md).

<!-- proof packages -->

## Lean

The proof repairs the density given a filler with the required properties. Construction of the Sobolev filler and joint continuity remain in the paper.

[Finite-spin sewing and exact density repair](lean/README.md)

<!-- /proof packages -->
