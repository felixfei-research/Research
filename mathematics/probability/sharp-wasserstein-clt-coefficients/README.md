[Research](../../../README.md) / [Probability and stochastic analysis](../README.md) · [All papers](../../../catalog/index.md)

# Sharp Wasserstein CLT coefficients for all lattice ranks

Felix Dongting Fei · December 17, 2026 (clarified December 24, 2026)

[**Paper**](proof.pdf) · [alphaXiv v2](https://www.alphaxiv.org/abs/2612.wasserstein-central-limit-lattice-rankv2.pdf) · [LaTeX](proof.tex) · [Earlier proof](proof.md) · [BibTeX](citation.bib) · [Exact arithmetic check](verify-hermite-gap.py)

For a fixed centred isotropic iid summand law with a finite (p+2)-moment, the paper identifies the first Gaussian Wasserstein coefficient for every finite p>1, including laws with only some lattice directions. In the nonlattice case it characterizes equality with the Hermite coefficient for p≥2. A smooth two-dimensional product law gives a strict gap for every p>2, without contradicting Bonis's upper bound or improving the universal multiplier.

Run the Python 3 standard-library script to check the rational order-four example. It reproduces the Gaussian moment matrix and strict rational inequality; it does not prove the transport limit.

[Lean: rank-one nonquadratic cell-cost counterexample (Part I, §5)](lean-nonquadratic-cell-cost/) for every real `p > 1` with `p ≠ 2`. This proves a strict improvement over the independent shifted cell at the same Haar phase and means, not a central limit theorem or an optimal cost.

[Bonis Corollary 1 / Eq. (5)](https://arxiv.org/html/2305.14248v4) provides a prior upper coefficient and discusses asymptotic optimality, not a separately formalized pointwise equality conjecture. The scalar exact formulas of [Rio](https://doi.org/10.1214/ECP.v16-1609) and [Jirak](https://arxiv.org/abs/2612.02925v1) are inputs, not novel contributions.

<!-- proof packages -->

## Lean

<details>
<summary>6 proof packages</summary>

- [Rational fourth-order Wasserstein gap certificate](lean/README.md)
- [Quantitative quartic comparison for the actual iid example](lean-actual-quartic-gap/README.md)
- [A strict Hermite gap for the actual two-dimensional Wasserstein CLT](lean-actual-strict-hermite-gap/README.md)
- [Equality in the Hermite bound for the Gaussian Wasserstein problem](lean-hermite-equality/README.md)
- [The nonquadratic rank-one cell-cost counterexample](lean-nonquadratic-cell-cost/README.md)
- [Quadratic cell cost and variational coefficient](lean-quadratic-all-ranks/README.md)

</details>

<!-- /proof packages -->
