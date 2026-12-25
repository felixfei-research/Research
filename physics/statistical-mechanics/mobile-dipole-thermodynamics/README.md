[Research](../../../README.md) / [Statistical mechanics](../README.md) · [All papers](../../../catalog/index.md)

# Hard-core dipoles in an applied field: bulk and shape-dependent thermodynamics

Felix Dongting Fei · December 17, 2026 (revised December 24, 2026)

[**Paper**](proof.pdf) · [alphaXiv v3](https://www.alphaxiv.org/abs/2612.hard-core-dipoles-shape-thermodynamicsv3.pdf) · [Proof](proof.md) · [LaTeX](proof.tex) · [BibTeX](citation.bib)

We derive a shape-dependent thermodynamic limit for **mobile hard-core dipoles in an applied field**, addressing the continuum problem described by [Lebowitz in 2022](https://arxiv.org/pdf/2202.01760#page=7). A local convex free-energy cost couples to the whole-space longitudinal projection, allowing both density and polarization to vary across the sample.

The variational law holds for the specified classical, Bose and Fermi models in three dimensions at positive temperature and canonical density below close packing. Strict polarization holds at every nonzero field for classical and quantum rotor fluids at positive density, and at sufficiently large fields for finite quantum spins.

The paper also treats lattice models. [Jiang et al., Theorem 1.1 and Lemma 5.1](https://arxiv.org/html/2612.10503v1) established the ellipsoid law and phase mixing for fixed classical lattice spins. The classical spatial-profile large-deviation principle and componentwise quantum concentration have distinct scopes.

## Original Zenodo edition

- [Thermodynamics of Hard-Core Dipoles in an Applied Field: A Local Bulk Law and the Nonlocal Shape Term](https://doi.org/10.5281/zenodo.25312912). This DOI identifies the original deposited manuscript; the current GitHub revision adds scope and proof clarifications.

[Lean proof of the reduced ellipsoid response](lean-ellipsoid-response/) gives the unique minimizing moment, the field derivative and the internal-field sign in Eq. (4). The Eq. (3) profile reduction uses the classical ellipsoid identity as an input; the microscopic law is not formalized here.

<!-- proof packages -->

## Lean

- [Truncated ellipsoid demagnetizing integrals](lean/README.md)
- [Variational ellipsoid response and internal-field sign](lean-ellipsoid-response/README.md)
- [Strict spheroidal shape dependence in an axial field](lean-spheroid-shape/README.md)

<!-- /proof packages -->
