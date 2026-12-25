[Research](../../../README.md) / [Mathematical physics](../README.md) · [All papers](../../../catalog/index.md)

# Proof of critical-coupling stability for fermionic Fröhlich polarons (U = 2α)

Felix Dongting Fei

The ultraviolet-untruncated many-fermion Fröhlich Hamiltonian is stable at the neutral coupling $U=2\alpha$ for fixed finite spin multiplicity. The ground-state energy has a linear lower bound in particle number and a finite thermodynamic energy per particle.

With electronic kinetic energy $T$ and spin multiplicity $q$, the quadratic form satisfies

$$
H_{N,2\alpha,\alpha}\geq \tfrac12 T-C_q(\alpha+\alpha^2)N.
$$

The proof cancels the long-range pair term before estimating the short fields. Stability for $U>2\alpha$ was proved by [Frank, Lieb, Seiringer and Thomas](https://doi.org/10.1007/s10240-011-0031-5).

[**Paper**](fermionic-frohlich-critical-neutral-stability.pdf) · [alphaXiv v2](https://www.alphaxiv.org/abs/2612.fermionic-frohlich-neutral-stabilityv2.pdf) · [LaTeX](fermionic-frohlich-critical-neutral-stability.tex) · [BibTeX citation](citation.bib)

The [one-polaron problem](../froehlich-polaron-minimal-mass-shell-edge/README.md) concerns the loss of a ground state at the edge of the mass shell.

<!-- proof packages -->

## Lean

Section 4 only. The Riesz identity and decomposition are inputs. The commutator bounds, exclusion estimate and stability theorem remain in the paper.

[Exact neutral-coupling cancellation for Fröhlich polarons](lean/README.md)

<!-- /proof packages -->
