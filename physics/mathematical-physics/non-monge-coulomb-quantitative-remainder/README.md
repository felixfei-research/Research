# Quantitative Coulomb zero-point remainder for explicit non-Monge data

Felix Dongting Fei · December 17, 2026

[Paper](proof.pdf) · [LaTeX](proof.tex) · [Full proof](proof.md) · [BibTeX](citation.bib) · [Lean branch-mass certificate](formalization/)

For an explicit smooth compactly supported three-electron density family in three dimensions, constructed from the two contact branches of OpenAI’s classical non-Monge example, the Coulomb constrained-search energy admits an absolute O(ε³⁄⁴) remainder after its √ε zero-point term. The result holds for normalized spinless bosonic and pure spin-½ fermionic wavefunctions with the exact physical number density 3ρ. It is a quantitative result for this family, not an arbitrary-N or general non-Monge rate, and it does not assert a positive lower bound on the absolute magnitude of the remainder or rate optimality. This wording follows the original manuscript’s Theorem 5.1; the PDF and its quantitative O title are unchanged.

The classical construction and original Monge nonattainment result are due to [OpenAI, September 25, 2026](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/A-counterexample-to-the-Monge-ansatz-for-the-three-marginal-Coulomb-cost-September-25-2026/paper.pdf), Lemma 3.1 and Proposition 4.1. The [general zero-point coefficient paper](https://doi.org/10.5281/zenodo.25312925) is a separate result and DOI; this quantitative supplement has no DOI yet.

The Lean attachment verifies the finite branch-mass contradiction under the stated exact mass hypotheses, not the contact geometry or quantitative analytic remainder.

Build the native AMS LaTeX source with `pdflatex proof.tex` twice (standard TeX Live with Latin Modern and microtype).
