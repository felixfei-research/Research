[Research](../../../README.md) / [Statistical mechanics](../README.md) · [All papers](../../../catalog/index.md)

# Algebraic correlation upper bounds for 2D XY models with inverse-fourth interactions

Felix Dongting Fei · December 17, 2026

[**Paper**](proof.pdf) · [alphaXiv v3](https://www.alphaxiv.org/abs/2612.xy-model-inverse-fourth-correlationsv3.pdf) · [Earlier proof](proof.md) · [LaTeX](proof.tex) · [BibTeX](citation.bib)

At the inverse-fourth interaction threshold, the two-dimensional ferromagnetic XY model satisfies an algebraic correlation bound at every positive temperature. This strengthens the logarithmic estimate of [Messager, Miracle-Solé and Ruiz (1984)](https://www.numdam.org/article/AIHPA_1984__40_1_85_0.pdf). For the spin two-point function,

$$
0\le C(x,y)\le A(1+d(x,y))^{-\delta},\qquad \delta>0.
$$

The constants depend only on the temperature-scaled envelope. The estimate applies to free subsets of the square lattice and to square tori, and passes to their thermodynamic limits.

## The marginal interaction

In the inverse-fourth cosine model this excludes the positive inverse-logarithmic power law proposed by [Pan, Fan and Deng, Eq. (35)](https://arxiv.org/abs/2609.39267v2) as a leading asymptotic in the free and periodic thermodynamic limits.

A correlation-dependent estimate for the cost of complex rotation first gives summability on logarithmic distance scales and then algebraic decay. The bound leaves the optimal exponent and the transition mechanism undetermined.

<!-- proof packages -->

## Lean

The [finite-volume theorem](lean-gibbs-decay/README.md) treats the normalized Gibbs law and passes the estimate to convergent correlations. Existence of thermodynamic limits is a separate question.

- [Separated-shell cost in the marginal XY model](lean/README.md)
- [Algebraic decay for the marginal two-dimensional XY model](lean-gibbs-decay/README.md)

<!-- /proof packages -->
