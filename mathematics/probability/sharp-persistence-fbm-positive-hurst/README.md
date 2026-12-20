# Sharp persistence for fractional Brownian motion with Hurst index above one half

**Felix Dongting Fei**

For each fixed Hurst index H in (1/2, 1), the manuscript sharpens the Sinai–Molchan persistence exponent for the original continuous unit-wall event on [0,T] to an asymptotic equivalent with a positive finite spectral prefactor. It also gives a nonexplicit fixed-H power remainder. It does not give an elementary prefactor, uniformity in H, a path law, or a result for the rough case H < 1/2.

[Manuscript PDF](sharp-persistence-fbm-positive-hurst.pdf) · [LaTeX source](sharp-persistence-fbm-positive-hurst.tex)

## Citation

Felix Dongting Fei. “Sharp persistence for fractional Brownian motion with Hurst index above one half.” Research manuscript, 2026-12-19. [Public record](https://github.com/felixfei-research/Research/tree/main/mathematics/probability/sharp-persistence-fbm-positive-hurst).

## Lean supplement

[Partial Lean formalization](lean-ordinary-sharp-prefactor/) · [Source archive](lean-ordinary-sharp-prefactor/lean-ordinary-sharp-prefactor-v4.tar.gz)

The supplement verifies the sharp equivalent for the continuous closed unit-wall probability at each fixed \(1/2 < H < 1\), given the standard continuous Gaussian reference law and Molchan's classical logarithmic exponent. It does not formalize the small-wall reformulation, strict-to-closed-wall comparison, or fixed-H power remainder.
