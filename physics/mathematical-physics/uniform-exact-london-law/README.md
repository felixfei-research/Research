[Research](../../../README.md) / [Mathematical physics](../README.md) · [All papers](../../../catalog/index.md)

# Proof of the London dispersion law uniformly over finite hydrogen arrays

Felix Dongting Fei · December 17, 2026

[**Paper**](proof.pdf) · [alphaXiv v3](https://www.alphaxiv.org/abs/2612.london-law-hydrogen-atomsv3.pdf) · [LaTeX](proof.tex) · [Earlier proof](proof.md) · [BibTeX](citation.bib)

[Earlier remainder estimates](https://arxiv.org/abs/1308.4808v2) required the separation between atoms to increase with the number of atoms. For hydrogen, the London law holds uniformly over all finite arrays, with no relation between the atom count and the minimum separation.

For a neutral hydrogen array with clamped protons at positions $y_i$, the exact Born–Oppenheimer ground-energy shift satisfies

$$
\Delta E\sim -C_6\sum_{i \lt j}|y_i-y_j|^{-6}.
$$

The relative error tends to zero as the minimum separation diverges, uniformly in the number and configuration of atoms and in each allowed total-spin sector.

After subtraction of the exact dimer energies, the [Axilrod–Teller–Muto term](../uniform-electronic-axilrod-teller/README.md) gives the leading three-body contribution.

<!-- proof packages -->

## Lean

Actual two-sided variational London law for N ≥ 2 on the physical weak H¹ domain, unrestricted and each nonempty total-spin sector, with the coefficient identified as the physical complex two-atom self-adjoint operator inverse pairing. The full manybody Hamiltonian spectral-bottom identification and numerical C₆ remain external.

- [Coercive-form exhaustion for the London pair resolvent](lean/README.md)
- [Uniform two-sided London law with the physical complex two-atom operator coefficient](lean-physical-london-law/README.md)
- [Uniform London upper bound from local physical form data](lean-uniform-relative-upper/README.md)

<!-- /proof packages -->
