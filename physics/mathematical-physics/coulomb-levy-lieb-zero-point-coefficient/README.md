# Exact zero-point coefficient for the three-dimensional Coulomb Levy–Lieb functional

Felix Dongting Fei · December 17, 2026

For every fixed N ≥ 2 in three dimensions and every probability density ρ with √ρ in H¹, the Coulomb Levy–Lieb functional has a sharp square-root kinetic-parameter correction, given by the infimum of a zero-point oscillator functional over Coulomb-optimal transport plans. The number density is Nρ. The result includes both spinless bosons and pure spin-½ fermions with the exact prescribed density. It proves matching plan-level lower bounds and recovery, with an o(√ε) remainder but no quantitative higher-order remainder or minimizer claim.

[Proof](proof.md) · [PDF](proof.pdf) · [LaTeX](proof.tex) · [Cite](citation.bib)

Compile the source with `pdflatex proof.tex` twice (standard TeX Live with AMS packages, Latin Modern and microtype). The PDF on GitHub is a typesetting revision with the same mathematical claims. The original PDF remains available as v1 below.

## Zenodo

- [v2: native AMS LaTeX typesetting](https://doi.org/10.5281/zenodo.25314241)
- [v1: original release](https://doi.org/10.5281/zenodo.25312925)

## Lean verification of selected lemmas

[Lean sources and build instructions](formalization/): the finite-dimensional remote-center estimate and the sharp real-scalar one-dimensional oscillator lower bound for compactly supported C¹ functions. These are supporting lemmas, not a formalization of the full Coulomb Levy–Lieb theorem. This attachment is on GitHub and is not part of either Zenodo PDF.
