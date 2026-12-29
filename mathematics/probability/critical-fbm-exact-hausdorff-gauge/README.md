[Research](../../../README.md) / [Probability and stochastic analysis](../README.md) · [All papers](../../../catalog/index.md)

# Talagrand’s conjecture and the exact Hausdorff measure of fractional Brownian ranges in the critical dimension

Felix Dongting Fei · 2026-12-20

[Talagrand (1998)](https://doi.org/10.1007/s004400050200) proved finiteness at the critical Hausdorff gauge and conjectured positivity. For isotropic fractional Brownian motion, the matching lower bound holds on the range of every compact parameter box with nonempty interior. The range measure is almost surely a deterministic positive multiple of occupation measure.

For $N$ parameters, values in $\mathbb R^d$ and $Hd=N$, the gauge at small radii is

$$
\phi(r)=r^d\log(1/r)\log\log\log(1/r).
$$

The occupation identity holds simultaneously for all Borel sets. The proof does not evaluate the multiplier. The ordinary planar Brownian case is classical.

[**Paper**](critical-fbm-hausdorff-gauge.pdf) · [alphaXiv v5](https://www.alphaxiv.org/abs/2612.critical-fractional-brownian-hausdorff-gaugev5.pdf) · [LaTeX](critical-fbm-hausdorff-gauge.tex) · [BibTeX](citation.bib)

**Citation:** Felix Dongting Fei, “The exact Hausdorff gauge of critical fractional Brownian ranges,” 2026.

<!-- proof packages -->

## Lean

The main declaration proves the critical lower bound and occupation identity for the given isotropic Gaussian law. See the [endpoint audit](lean/AuditMainManuscript.lean).

[Critical fractional Brownian ranges: exact Hausdorff gauge and occupation identity](lean/README.md)

<!-- /proof packages -->
