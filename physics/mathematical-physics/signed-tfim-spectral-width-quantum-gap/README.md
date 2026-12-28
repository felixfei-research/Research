[Research](../../../README.md) / [Mathematical physics](../README.md) · [All papers](../../../catalog/index.md)

# Sharp quantum gap bound for signed transverse-field Ising couplings

Felix Dongting Fei · December 17, 2026

[**Paper**](proof.pdf) · [LaTeX](proof.tex) · [Theorem and proof guide](proof.md) · [BibTeX](citation.bib)

For arbitrary finite signed couplings and longitudinal fields, if the spectral width $w$ of the interaction matrix is less than the minimum transverse field $\eta$, the full quantum gap is at least $2\sqrt{\eta(\eta-w)}$. A collective-spin sequence attains the bound asymptotically.

[Vuong](https://arxiv.org/abs/2610.02079v1) used the spectral width of the interaction to control finite-temperature Gibbs sampling. Here it controls the separation of the two lowest energies uniformly in system size, without an absolute row-sum restriction.

[Lean: finite spectral-gap lower bound](lean/) · [Lean: subcritical saturation and critical zero for the uniform rank-one sequence](lean/COLLECTIVE-LIMITS.md). [Lean: effective dipole bounds and common-sign high-field gap](lean-effective-dipole/) for separated finite arrays of 3D point dipoles, not microscopic materials.

<!-- proof packages -->

## Lean

The [finite spectral bound](lean/README.md) applies to finite signed couplings and arbitrary longitudinal fields. The [collective full-matrix limits](lean/COLLECTIVE-LIMITS.md) prove asymptotic sharpness for each fixed subcritical width and a zero gap at critical width.

- [Lean supplement: full signed TFIM gap and collective full-matrix limits](lean/README.md)
- [Effective dipole doublets: uniform operator norm and quantum gap](lean-effective-dipole/README.md)

<!-- /proof packages -->
