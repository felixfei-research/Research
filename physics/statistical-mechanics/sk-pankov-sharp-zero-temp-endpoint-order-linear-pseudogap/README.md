[Research](../../../README.md) / [Statistical mechanics](../README.md) · [All papers](../../../catalog/index.md)

# Linear-order pseudogap in the zero-temperature Sherrington–Kirkpatrick model

Felix Dongting Fei · 21 December 2026

In the pure zero-field Sherrington–Kirkpatrick model, the terminal density of the zero-temperature Parisi cavity field vanishes at linear order. The proof establishes the small-field scaling observed numerically by [Sommers and Dupont (1984)](https://doi.org/10.1088/0022-3719/17/32/012) and predicted by [Pankov (2006)](https://arxiv.org/abs/cond-mat/0512253), without assuming a similarity profile.

Uniformly near $(t,x)=(1,0)$, the cavity density satisfies

$$
p_t(x)\asymp \sqrt{1-t}+|x|.
$$

The terminal density is continuous with $p_1(x)\asymp |x|$ near zero. The corresponding orders of the Parisi minimizer and its derivative are $\gamma(t)\asymp(1-t)^{-1/2}$ and $\gamma'(t)\asymp(1-t)^{-3/2}$. The two-sided bounds leave the limiting slope undetermined.

[**Paper**](./sk-pankov-sharp-zero-temp-endpoint-order-linear-pseudogap.pdf) · [alphaXiv v4](https://www.alphaxiv.org/abs/2612.sherrington-kirkpatrick-cavity-field-pseudogapv4.pdf) · [LaTeX](./sk-pankov-sharp-zero-temp-endpoint-order-linear-pseudogap.tex) · [Citation (BibTeX)](./CITATION.bib)

The date identifies the manuscript version, not a publication date.

<!-- proof packages -->

## Lean

The endpoint deductions use explicit analytic and probabilistic inputs, including regularity of the Parisi solution and moment identities.

[Sherrington–Kirkpatrick endpoint orders and terminal cavity law](lean/README.md)

<!-- /proof packages -->
