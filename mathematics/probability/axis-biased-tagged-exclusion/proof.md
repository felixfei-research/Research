# Diffusive invariance principle for the ordinary tagged particle in two-dimensional finite-range asymmetric exclusion

Felix Dongting Fei · December 17, 2026 · revised December 25, 2026 · alphaXiv v5

**The complete current proof is the [24-page PDF](proof.pdf) and its [native LaTeX](proof.tex).** This Markdown page is an overview and version index, not a second edited copy of the argument.

## Main theorem

Let $p:\mathbb Z^2\setminus\lbrace 0\rbrace\to[0,\infty)$ have finite support generating $\mathbb Z^2$ under symmetrization, with $v=\sum_z zp(z)\ne0$. At density $\rho\in(0,1)$, start from the stationary Bernoulli Palm law and distinguish the ordinary particle at the occupied origin. There exists a symmetric positive-definite covariance $\Sigma$ such that

$$
T^{-1/2}\big[X_{Tt}-(1-\rho)vTt\big]
$$

converges in Skorokhod law to Brownian motion with covariance $\Sigma$ per unit time, and $T^{-1}\mathrm{Cov}(X_T)\to\Sigma$.

## Corrected vertical shift

In §4 the vertical tag shift factors as $U=T_y P$. Replacing $U$ by the translation $T_y$ in the mean-vacancy contribution leaves the term

$$
\frac{(1-\rho)v_y}{2}\left[T_y(P-I)-(P^{\ast}-I)T_y^{\ast}\right].
$$

The earlier argument omitted this unpinned term. Section 4.1 proves the sector bound and the low-momentum estimate using the two-row permutation and local cycle decomposition. Section 8 uses the estimates in the weighted transport and cutoff arguments.

## Proof structure

- Sections 2–4: geometry, common graph core, both-time ergodicity and exact skew identities.
- Sections 5–7: true two-pin capacity, true-to-free fixed-degree trace and weighted trace/local lower-block estimates. The full-momentum collision estimate is (6.1).
- Section 8: ballistic estimate, cutoff, true vertical conveyor, low-frequency shift under the vacancy energy and fixed-input skew closure. The cutoff acts as the identity on constants.
- Section 9: tagged functional limit and covariance, including the forward/backward maximal bound.
- Section 10: extension to arbitrary finite-range rates with the same nonzero drift, corrector and nondegeneracy.

The result is for the ordinary tag only, not density fluctuations or second-class particles. The companion [Lean certificate](lean/) verifies the vertical conveyor geometry from the earlier version, not these full analytic estimates or the stochastic limit.

## Version history and prior work

[alphaXiv v5](https://www.alphaxiv.org/abs/2612.two-dimensional-tagged-particle-asymmetric-exclusionv5.pdf) restores the original public release date on the title page. The theorem and proof are unchanged.

[alphaXiv v4](https://www.alphaxiv.org/abs/2612.two-dimensional-tagged-particle-asymmetric-exclusionv4.pdf) clarifies the distinction between variance bounds and the functional limit theorem in the abstract. The proof is unchanged.

[alphaXiv v3](https://www.alphaxiv.org/abs/2612.two-dimensional-tagged-particle-asymmetric-exclusionv3.pdf) expands the estimates for the vertical shift and the finite-range argument. The corrected [alphaXiv v2 manuscript](https://www.alphaxiv.org/abs/2612.two-dimensional-tagged-particle-asymmetric-exclusionv2.pdf) supersedes [GitHub version 3](https://github.com/felixfei-research/Research/blob/afc0a1f5a2458b578dc625cd32e9d67bf97e41c4/mathematics/probability/axis-biased-tagged-exclusion/proof.pdf) (alphaXiv v1). The theorem and hypotheses are unchanged. [Version 2 full Markdown](https://github.com/felixfei-research/Research/blob/735eca52d3fca7bf2aca922e17e0525fa29aa1f5/mathematics/probability/axis-biased-tagged-exclusion/proof.md) and [original PDF](https://github.com/felixfei-research/Research/blob/735eca52d3fca7bf2aca922e17e0525fa29aa1f5/mathematics/probability/axis-biased-tagged-exclusion/proof.pdf) remain in the immutable public record.

Sethuraman, [Diffusive variance for a tagged particle in d≤2 asymmetric simple exclusion](https://alea.impa.br/articles/v1/01-13.pdf) (2006), is the low-dimensional tagged variance and open invariance-principle antecedent. The cited zero-mean tagged sector and form comparisons are in [Sethuraman 2003](https://archive.math.arizona.edu/sethuram/papers/2003_comp_H%28-1%29_AP.pdf). Moulard [arXiv:2610.18847](https://arxiv.org/abs/2610.18847) concerns density and second-class fluctuations, not the ordinary tag. The complete bibliography is in the current PDF.
