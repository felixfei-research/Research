[Research](../../../README.md) / [Probability and stochastic analysis](../README.md) · [All papers](../../../catalog/index.md)

# A disproof of the Molchan–Khokhlov persistence conjecture for integrated fractional Brownian motion

Felix Dongting Fei · 19 December 2026 · Revised 24 December 2026

[**Paper**](integrated-fbm-strict-persistence.pdf) · [alphaXiv v5](https://www.alphaxiv.org/abs/2612.fractional-brownian-persistence-comparisonsv5.pdf) · [LaTeX](integrated-fbm-strict-persistence.tex) · [BibTeX](citation.bib)

The one-sided persistence exponent of integrated fractional Brownian motion is strictly asymmetric at complementary Hurst indices. For $I_H(t)=\int_0^t B_H(u)\,du$, Theorem 1 gives

$$
\theta_I(H)>\theta_I(1-H),\qquad 0 \lt H \lt \tfrac{1}{2}.
$$

In a [2002 preprint](https://arxiv.org/abs/math/0212281) published in 2004, [Molchan and Khokhlov, §5](https://doi.org/10.1023/B:JOSS.0000012512.18060.a5) conjectured a small-value law implying $\theta_I(H)=H(1-H)$. The strict comparison rules out this symmetric formula, even though the [endpoint asymptotics of Aurzada and Kilian](https://arxiv.org/abs/2007.01254) agree with its leading terms.

The exponent is defined by the one-sided survival law

$$
\Pr\left(\sup_{0\le t\le T} I_H(t)\le 1\right)
=T^{-\theta_I(H)+o(1)}.
$$

## Spectral comparison

A uniform time dilation in [Molchan’s Lamperti spectrum](https://arxiv.org/abs/2509.10265v12) makes the spectral comparison strict. The persistence comparison of [Feldheim, Feldheim and Mukherjee](https://doi.org/10.1002/cpa.22255) then yields strict monotonicity in the integration order $\alpha>1-H$ for fixed $H$. The appendix gives a separate time-domain proof for $H=1/4$ and $3/4$.

## Citation

Felix Dongting Fei. “Strict persistence comparisons for integrated fractional Brownian motion.” Research manuscript, publicly released 2026-12-20 UTC.

The [original public manuscript](https://github.com/felixfei-research/Research/blob/afc0a1f5a2458b578dc625cd32e9d67bf97e41c4/mathematics/probability/integrated-fbm-strict-persistence/integrated-fbm-strict-persistence.pdf) and [source](https://github.com/felixfei-research/Research/blob/afc0a1f5a2458b578dc625cd32e9d67bf97e41c4/mathematics/probability/integrated-fbm-strict-persistence/integrated-fbm-strict-persistence.tex) are preserved. The revision expands the covariance calculation and Gaussian comparison in the appendix.

<!-- proof packages -->

## Lean

The formalization covers uniform spectral dilation for the normalized Lamperti products. Identification of the spectra and the Gaussian persistence comparison remain analytic inputs.

[Normalized Lamperti spectral product tails and strict rate comparison](lean/README.md)

<!-- /proof packages -->
