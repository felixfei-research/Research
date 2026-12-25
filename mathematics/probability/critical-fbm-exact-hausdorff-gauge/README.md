[Research](../../../README.md) / [Probability and stochastic analysis](../README.md) · [All papers](../../../catalog/index.md)

# Exact Hausdorff measure of critical fractional Brownian ranges

Felix Dongting Fei · 2026-12-20

For classical isotropic multiparameter fractional Brownian motion in the critical dimension, the paper proves positivity of the range measure at the critical Hausdorff gauge, complementing Talagrand’s finiteness bound. It identifies this measure as a deterministic positive multiple of occupation measure.

For $N$ parameters, values in $\mathbb R^d$ and $Hd=N$, the gauge at small radii is

$$
\phi(r)=r^d\log(1/r)\log\log\log(1/r).
$$

The occupation identity holds simultaneously for all Borel sets. The proof does not evaluate the multiplier. The ordinary planar Brownian case is classical.

[**Paper**](critical-fbm-hausdorff-gauge.pdf) · [alphaXiv v2](https://www.alphaxiv.org/abs/2612.critical-fractional-brownian-hausdorff-gaugev2.pdf) · [LaTeX](critical-fbm-hausdorff-gauge.tex) · [BibTeX](citation.bib)

**Citation:** Felix Dongting Fei, “The exact Hausdorff gauge of critical fractional Brownian ranges,” 2026.

<!-- proof packages -->

## Lean

The main declaration proves the critical lower bound and occupation identity for the given isotropic Gaussian law. See the [endpoint audit](lean/AuditMainManuscript.lean).

[Critical fractional Brownian ranges: exact Hausdorff gauge and occupation identity](lean/README.md)

<!-- /proof packages -->
