# Sharp Wasserstein central limit coefficients at every lattice rank

**Felix Dongting Fei · December 17, 2026**

For a fixed centred isotropic iid summand law with a finite (p+2)-moment, the paper identifies the first Gaussian Wasserstein coefficient for every finite p>1, including laws with only some lattice directions. In the nonlattice case it characterizes equality with the Hermite coefficient for p≥2. A smooth two-dimensional product law gives a strict gap for every p>2, without contradicting Bonis's upper bound or improving the universal multiplier.

[PDF](proof.pdf) · [LaTeX](proof.tex) · [Text](proof.md) · [BibTeX](citation.bib) · [Exact arithmetic check](verify-hermite-gap.py)

Run the Python 3 standard-library script to check the rational order-four example. It reproduces the Gaussian moment matrix and strict rational inequality; it does not prove the transport limit.

[Lean: rank-one nonquadratic cell-cost counterexample (Part I, §5)](lean-nonquadratic-cell-cost/) for every real `p > 1` with `p ≠ 2`. This proves a strict improvement over the independent shifted cell at the same Haar phase and means, not a central limit theorem or an optimal cost.
