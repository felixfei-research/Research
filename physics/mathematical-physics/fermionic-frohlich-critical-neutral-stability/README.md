[Research](../../../README.md) / [Mathematical physics](../README.md) · [All papers](../../../catalog/index.md)

# Proof of critical-coupling stability for fermionic Fröhlich polarons (U = 2α)

Felix Dongting Fei

We resolve the fermionic endpoint of the stability problem posed by [Frank, Lieb, Seiringer and Thomas](https://doi.org/10.1007/s10240-011-0031-5) in 2011. Their lower bound for $U>2\alpha$ tends to minus infinity as $U$ decreases to $2\alpha$.

At equality, the Fröhlich Hamiltonian without an ultraviolet cutoff has a lower bound linear in particle number for every fixed finite spin multiplicity. The ground-state energy per particle has a finite thermodynamic limit.

With electronic kinetic energy $T$ and spin multiplicity $q$, the quadratic form satisfies

$$
H_{N,2\alpha,\alpha}\geq \tfrac12 T-C_q(\alpha+\alpha^2)N.
$$

A position-dependent decomposition of the phonon field cancels the Coulomb pair term exactly before the short-range fields are estimated.

[**Paper**](fermionic-frohlich-critical-neutral-stability.pdf) · [alphaXiv v4](https://www.alphaxiv.org/abs/2612.fermionic-frohlich-neutral-stabilityv4.pdf) · [LaTeX](fermionic-frohlich-critical-neutral-stability.tex) · [BibTeX citation](citation.bib)

The [one-polaron problem](../froehlich-polaron-minimal-mass-shell-edge/README.md) concerns the loss of a ground state at the edge of the mass shell.

<!-- proof packages -->

## Lean

The first inequality in Theorem 1 for the actual canonical self-adjoint infinite physical Fock Hamiltonian, with exact form graph, Rayleigh-form correspondence, real-resolvent spectral lower bound and the ordinary nonsharp mixed-spin kinetic Lieb–Thirring inequality proved. Thermodynamic limit and separate UV-cutoff strong-resolvent construction remain outside the formalization.

- [Exact neutral-coupling cancellation for Fröhlich polarons](lean/README.md)
- [Neutral Fröhlich stability for the actual self-adjoint infinite Fock Hamiltonian](lean-physical-neutral-stability/README.md)

<!-- /proof packages -->
