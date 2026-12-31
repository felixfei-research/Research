[Research](../../../README.md) / [Geometry](../README.md) · [All papers](../../../catalog/index.md)

# Proof of the Wang–Hoskins–Rachh–Barnett semidisk conjecture

Felix Dongting Fei · 17 December 2026

[**Paper**](proof.pdf) · [Proof](proof.md) · [LaTeX](proof.tex) · [BibTeX](citation.bib)

For the normalized first Dirichlet eigenfunction on every bounded convex planar domain, the maximum scale-invariant boundary flux is the semidisk value, and only semidisks attain it. This proves Wang–Hoskins–Rachh–Barnett Conjecture 3 with the Sobolev normal trace, including nonsmooth convex domains.

[Lean proof of semidisk model attainment](lean-first-mode/) gives the first Dirichlet Rayleigh eigenvalue and normalized first mode, and proves that the diameter midpoint attains the sharp semidisk flux ratio. It does not cover the universal bound or equality classification for convex domains.

The related [free-plate isoperimetric theorem](../../analysis/chasman-free-plate-isoperimetric/README.md) characterizes the ball as the unique maximizer of the first positive eigenvalue at fixed volume and positive tension.

<!-- proof packages -->

## Lean

The [complete original theorem](lean-full-paper/README.md) proves the actual physical sharp boundary flux, every convex equality case, and the true midpoint peak (119 new native proof modules /317 named audits).

<details>
<summary>4 proof packages</summary>

- [Classical radial comparison for the semidisk heat-flux bound](lean/README.md)
- [The semidisk's first mode attains the midpoint peak heat flux](lean-first-mode/README.md)
- [Complete original sharp semidisk peak heat flux](lean-full-paper/README.md)
- [The sharp semidisk comparison and equality rigidity](lean-sharp-convex-comparison/README.md)

</details>

<!-- /proof packages -->
