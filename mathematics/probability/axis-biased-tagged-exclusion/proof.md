# Diffusive invariance principle for the ordinary tagged particle in two-dimensional finite-range asymmetric exclusion

Felix Dongting Fei · December 17, 2026 · revised December 24, 2026 · Version 3

**The complete current proof is the [17-page PDF](proof.pdf) and its [native LaTeX](proof.tex).** This Markdown page is an overview and version index, not a second edited copy of the argument.

## Main theorem

Let $p:\mathbb Z^2\setminus\{0\}\to[0,\infty)$ have finite support generating $\mathbb Z^2$ under symmetrization, with $v=\sum_z zp(z)\ne0$. At density $\rho\in(0,1)$, start from the stationary Bernoulli Palm law and distinguish the ordinary particle at the occupied origin. There exists a symmetric positive-definite covariance $\Sigma$ such that
$$
T^{-1/2}\big[X_{Tt}-(1-\rho)vTt\big]
$$
converges in Skorokhod law to Brownian motion with covariance $\Sigma$ per unit time, and $T^{-1}\operatorname{Cov}(X_T)\to\Sigma$.

## Proof structure

- Sections 2–4: geometry, common graph core, both-time ergodicity and exact skew identities.
- Sections 5–7: true two-pin capacity, true-to-free fixed-degree trace and weighted trace/local lower-block estimates. The full-momentum collision estimate is (6.1).
- Section 8: ballistic estimate, cutoff, true vertical conveyor, low-frequency shift under the vacancy energy and fixed-input skew closure. The cutoff acts as the identity on constants.
- Section 9: tagged functional limit and covariance, including the forward/backward maximal bound.
- Section 10: extension to arbitrary finite-range rates with the same nonzero drift, corrector and nondegeneracy.

The result is for the ordinary tag only, not density fluctuations or second-class particles. The companion [Lean certificate](lean/) verifies the vertical conveyor geometry from the earlier version, not these full analytic estimates or the stochastic limit.

## Version history and prior work

Version 3 expands the proof of the same theorem in Version 2. No new broader result is claimed. [Version 2 full Markdown](https://github.com/felixfei-research/Research/blob/735eca52d3fca7bf2aca922e17e0525fa29aa1f5/mathematics/probability/axis-biased-tagged-exclusion/proof.md) and [original PDF](https://github.com/felixfei-research/Research/blob/735eca52d3fca7bf2aca922e17e0525fa29aa1f5/mathematics/probability/axis-biased-tagged-exclusion/proof.pdf) remain in the immutable public record.

Sethuraman, [Diffusive variance for a tagged particle in d≤2 asymmetric simple exclusion](https://alea.impa.br/articles/v1/01-13.pdf) (2006), is the low-dimensional tagged variance and open invariance-principle antecedent. The cited zero-mean tagged sector and form comparisons are in [Sethuraman 2003](https://archive.math.arizona.edu/sethuram/papers/2003_comp_H%28-1%29_AP.pdf). Moulard [arXiv:2610.18847](https://arxiv.org/abs/2610.18847) concerns density and second-class fluctuations, not the ordinary tag. The complete bibliography is in the current PDF.
