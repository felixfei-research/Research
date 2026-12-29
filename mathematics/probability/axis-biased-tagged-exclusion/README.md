[Research](../../../README.md) / [Probability and stochastic analysis](../README.md) · [All papers](../../../catalog/index.md)

# Diffusive limit of the ordinary tagged particle in 2D finite-range asymmetric exclusion

Felix Dongting Fei · December 17, 2026 · Corrected 24 December 2026 · Revised 25 December 2026

[**Paper**](proof.pdf) · [alphaXiv v5](https://www.alphaxiv.org/abs/2612.two-dimensional-tagged-particle-asymmetric-exclusionv5.pdf) · [LaTeX](proof.tex) · [Overview and version history](proof.md) · [BibTeX](citation.bib)

[Sethuraman (2006)](https://arxiv.org/pdf/math/0701660#page=2) established diffusive-order variance bounds for the ordinary tagged particle in two-dimensional asymmetric exclusion. We prove a functional central limit theorem for the entire centred trajectory and convergence of its rescaled covariance to the same positive-definite Brownian covariance matrix.

The theorem assumes stationary Bernoulli Palm initial data and finite-range jump rates with nonzero drift and generating symmetrized support.

## Correction to the proof

The [previous manuscript](https://github.com/felixfei-research/Research/blob/afc0a1f5a2458b578dc625cd32e9d67bf97e41c4/mathematics/probability/axis-biased-tagged-exclusion/proof.pdf) (GitHub version 3, alphaXiv v1) omitted a degree-preserving term in the vertical part of the antisymmetric generator. The corrected proof in [§4.1](proof.pdf#page=6) controls the two-row permutation in the energy norm and at low momentum. Section 8 incorporates these estimates into the commutator bounds. The statement of Theorem 1.1 is unchanged.

[Earlier source](https://github.com/felixfei-research/Research/blob/afc0a1f5a2458b578dc625cd32e9d67bf97e41c4/mathematics/probability/axis-biased-tagged-exclusion/proof.tex) · [Version 2](https://github.com/felixfei-research/Research/tree/735eca52d3fca7bf2aca922e17e0525fa29aa1f5/mathematics/probability/axis-biased-tagged-exclusion) · [One-dimensional finite-range exclusion](../one-dimensional-finite-range-tagged-exclusion/README.md)

The [vertical conveyor Lean supplement](lean/) addresses the discrete conveyor geometry. The [two-pin and row trace supplement](lean-two-pin-row-trace/) verifies the unrestricted square-summable two-pin and affected-row trace estimates, the fixed-pin slice energy bound, the actual ordered conveyor P−P* unrestricted row-sector bound and unrestricted R_P translation skew for finite homogeneous clouds, and actual physical two-dimensional momentum ball, both R_P sector bounds on the degreewise energy-Cauchy quotient, fixed-bond localization, actual nearest-neighbor analytic KV, joint vector functional comparison to the corrected marked martingale, strict covariance and actual all-real covariance convergence; classical Brownian FCLT follows using the external Whitt theorem (not a native general weak-convergence theorem). The full arbitrary finite-range stationary nonzero-drift theorem follows classically from the native model-specific inputs and external published theorems; the [classical terminal bridge](lean-two-pin-row-trace/classical-finite-range-fclt.md) includes strict covariance and physical covariance convergence. Native finite-range actual tagged analytic KV and strict covariance under explicit form/sector comparators; actual scalar corrected path and limiting predictable bracket, uniform compact normalized bracket scaling, Lindeberg and integer terminal diffusive displacement L² comparison. Actual reflected environment, global cloud energy-dual maximal and fixed H−1 additive scaled grid modulus estimates are proved. Native functional displacement comparison, vector limit data and generic weak FCLT remain pending. Neither package claims the full invariance principle, global sector or other weighted Fourier estimates.

<!-- proof packages -->

## Lean

- [The vertical conveyor in tagged exclusion](lean/README.md)
- [Lean supplement: two-pin and row trace capacity; conveyor, translation skew and low momentum and degreewise energy completion in two-dimensional tagged ASEP](lean-two-pin-row-trace/README.md)

<!-- /proof packages -->
