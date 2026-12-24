[Research](../../../README.md) / [Probability and stochastic analysis](../README.md) · [All papers](../../../catalog/index.md)

# Disproof of the one-sided Molchan–Khokhlov conjecture

Felix Dongting Fei · 19 December 2026 · Revised 24 December 2026

[**Paper**](integrated-fbm-strict-persistence.pdf) · [alphaXiv v2](https://www.alphaxiv.org/abs/2612.fractional-brownian-persistence-comparisonsv2.pdf) · [LaTeX](integrated-fbm-strict-persistence.tex) · [BibTeX](citation.bib)

Let $I_H(t)=\int_0^t B_H(u)\,du$ be integrated fractional Brownian motion. Write $\theta_I(H)$ for the exponent in the one-sided persistence law

$$
\Pr\left(\sup_{0\le t\le T} I_H(t)\le 1\right)
=T^{-\theta_I(H)+o(1)}.
$$

[Molchan and Khokhlov (2004), §5](https://doi.org/10.1023/B:JOSS.0000012512.18060.a5) conjectured a small-value law implying $\theta_I(H)=H(1-H)$. Theorem 1 establishes the strict comparison

$$
\theta_I(H)>\theta_I(1-H),\qquad 0 \lt H \lt \tfrac{1}{2}.
$$

The conjectured formula assigns equal exponents to each complementary pair. The inequality rules out that symmetry without determining either exponent separately. The result concerns one-sided persistence.

## Spectral comparison

A uniform time dilation in [Molchan’s Lamperti spectrum](https://arxiv.org/abs/2509.10265v12) makes the spectral comparison strict. The persistence comparison of [Feldheim, Feldheim and Mukherjee](https://doi.org/10.1002/cpa.22255) then yields strict monotonicity in the integration order $\alpha>1-H$ for fixed $H$. The appendix gives a separate time-domain proof for $H=1/4$ and $3/4$.

![Difference between the normalized Lamperti covariances at H = 3/4 and H = 1/4 over lags from −10 to 10.](covariance.svg)

*Appendix A.* For the normalized Lamperti transform of $I_H$, the covariance difference $r_{3/4}(\tau)-r_{1/4}(\tau)$ is positive for every nonzero lag. The figure plots the explicit covariance formula in the appendix.

## Citation

Felix Dongting Fei. “Strict persistence comparisons for integrated fractional Brownian motion.” Research manuscript, publicly released 2026-12-20 UTC.

The [original public manuscript](https://github.com/felixfei-research/Research/blob/afc0a1f5a2458b578dc625cd32e9d67bf97e41c4/mathematics/probability/integrated-fbm-strict-persistence/integrated-fbm-strict-persistence.pdf) and [source](https://github.com/felixfei-research/Research/blob/afc0a1f5a2458b578dc625cd32e9d67bf97e41c4/mathematics/probability/integrated-fbm-strict-persistence/integrated-fbm-strict-persistence.tex) are preserved. The revision expands the covariance calculation and Gaussian comparison in the appendix.

<!-- proof packages -->

## Lean

The formalization covers uniform spectral dilation for the normalized Lamperti products. Identification of the spectra and the Gaussian persistence comparison remain analytic inputs.

[Complementary Lamperti spectral dilation](lean/README.md)

<!-- /proof packages -->
