[Research](../../../README.md) / [Mathematical physics](../README.md) · [All papers](../../../catalog/index.md)

# Proof of the London dispersion law uniformly over finite hydrogen arrays

Felix Dongting Fei · December 17, 2026

[**Paper**](proof.pdf) · [alphaXiv v2](https://www.alphaxiv.org/abs/2612.london-law-hydrogen-atomsv2.pdf) · [LaTeX](proof.tex) · [Earlier proof](proof.md) · [BibTeX](citation.bib)

For a neutral hydrogen array with clamped protons at positions $y_i$, the exact Born–Oppenheimer ground-energy shift satisfies

$$
\Delta E\sim -C_6\sum_{i \lt j}|y_i-y_j|^{-6}.
$$

The relative error tends to zero as the minimum separation diverges, uniformly in the number and configuration of atoms and in each allowed total-spin sector.

After subtraction of the exact dimer energies, the [Axilrod–Teller–Muto term](../uniform-electronic-axilrod-teller/README.md) gives the leading three-body contribution.

<!-- proof packages -->

## Lean

The uniform upper estimate uses local form data. The matching lower bound remains in the manuscript.

- [Coercive-form exhaustion for the London pair resolvent](lean/README.md)
- [Uniform London upper bound from local physical form data](lean-uniform-relative-upper/README.md)

<!-- /proof packages -->
