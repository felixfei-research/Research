[Research](../../../README.md) / [Probability and stochastic analysis](../README.md) · [All papers](../../../catalog/index.md)

# Diffusive limit of the ordinary tagged particle in 2D finite-range asymmetric exclusion

Felix Dongting Fei · December 17, 2026 · Corrected 24 December 2026 · Revised 25 December 2026

[**Paper**](proof.pdf) · [alphaXiv v3](https://www.alphaxiv.org/abs/2612.two-dimensional-tagged-particle-asymmetric-exclusionv3.pdf) · [LaTeX](proof.tex) · [Overview and version history](proof.md) · [BibTeX](citation.bib)

For two-dimensional asymmetric exclusion under the stationary Bernoulli Palm law, the centred path of the ordinary tagged particle converges under diffusive scaling to Brownian motion with positive-definite covariance. The rescaled covariance converges to the same matrix. The theorem holds for finite-range rates with generating symmetrized support and nonzero drift.

## Correction to the proof

The [previous manuscript](https://github.com/felixfei-research/Research/blob/afc0a1f5a2458b578dc625cd32e9d67bf97e41c4/mathematics/probability/axis-biased-tagged-exclusion/proof.pdf) (GitHub version 3, alphaXiv v1) omitted a degree-preserving term in the vertical part of the antisymmetric generator. The corrected proof in [§4.1](proof.pdf#page=5) controls the two-row permutation in the energy norm and at low momentum. Section 8 incorporates these estimates into the commutator bounds. The statement of Theorem 1.1 is unchanged.

[Earlier source](https://github.com/felixfei-research/Research/blob/afc0a1f5a2458b578dc625cd32e9d67bf97e41c4/mathematics/probability/axis-biased-tagged-exclusion/proof.tex) · [Version 2](https://github.com/felixfei-research/Research/tree/735eca52d3fca7bf2aca922e17e0525fa29aa1f5/mathematics/probability/axis-biased-tagged-exclusion) · [One-dimensional finite-range exclusion](../one-dimensional-finite-range-tagged-exclusion/README.md)

The [Lean supplement](lean/) addresses discrete conveyor geometry, not the full invariance principle.

<!-- proof packages -->

## Lean

[The vertical conveyor in tagged exclusion](lean/README.md)

<!-- /proof packages -->
