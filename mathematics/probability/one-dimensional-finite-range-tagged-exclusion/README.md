[Research](../../../README.md) / [Probability and stochastic analysis](../README.md) · [All papers](../../../catalog/index.md)

# Diffusive invariance principle for the ordinary tagged particle in one-dimensional finite-range asymmetric exclusion

We extend the Brownian limit for an ordinary tagged particle in one-dimensional asymmetric exclusion to finite-range jumps that permit overtaking. For a generating kernel with nonzero mean $m$ and a stationary Bernoulli Palm start at density $\rho$, the rescaled covariance converges and the limiting variance rate is at least $(1-\rho)|m|$.

Nearest-neighbour jumps preserve particle order. Beyond that case, [Sethuraman (2006)](https://arxiv.org/abs/math/0701660) obtained variance bounds in the Laplace-transform sense. The path limit requires control of the changing rank of the tagged particle as well as the particle current.

**Related work.** [Xuyang Peng, Hexagon 2612.02452v1](https://hexagonmath.org/2612.02452v1), Theorems 1.1–1.2, studies characteristic KPZ occupation-height scaling in finite-range asymmetric exclusion. This paper instead tracks the physical ordinary tagged particle at its diffusive off-characteristic scale, including overtaking rank and covariance convergence. The original exact PDF was publicly available by December 22, 2026, 14:27:20 UTC ([fixed version](https://github.com/felixfei-research/Research/blob/c37f41c6a4846d2bbac755cca2b4f330991ede7c/mathematics/probability/one-dimensional-finite-range-tagged-exclusion/one-dimensional-finite-range-tagged-exclusion.pdf)). The revision adds this related citation; no theorem is changed.

[**Paper**](one-dimensional-finite-range-tagged-exclusion.pdf) · [alphaXiv v5](https://www.alphaxiv.org/abs/2612.tagged-particle-asymmetric-exclusionv5.pdf) · [LaTeX](one-dimensional-finite-range-tagged-exclusion.tex) · [Citation](citation.bib)

Lean: [the finite rank-flux and marked current identities](lean/) are kernel-verified. The stochastic limit and covariance theorem are not formalized in this package.

<!-- proof packages -->

## Lean

[Tagged exclusion: finite-rank flux and current in Lean 4](lean/README.md)

<!-- /proof packages -->
