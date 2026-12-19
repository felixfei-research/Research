# The full square-torus physical LLL sector

This supplement connects the [projected Fourier proof](../proof.tex) to the full lowest-Landau-level sector on a zero-twist square magnetic torus. It includes both spin states, zero Zeeman energy, and the zero-mode-removed Coulomb coefficients. The assertions are a uniformly positive charge activation at filling one and a lower bound linear in the number of added or removed particles in the stated near-filling window. They do not assert a neutral gap or identify an optimal excitation.

**Classical spectral input.** Denis Périce, [Multiple Landau level filling for a large magnetic field limit of 2D fermions](https://arxiv.org/abs/2212.03780), §II.3, Eq. (39), gives the complete orthonormal basis of the square magnetic torus LLL in Landau gauge. At magnetic length one, the coordinate rotation and conjugation identify precisely that basis, including the original flux labels, with the theta basis already used to compute the compression. The rotation preserves the mode lattice and lengths; conjugation reverses the Fourier signs, and the real radial pair potential has the same Fourier coefficients. The package does not construct the self-adjoint magnetic Laplacian or prove Périce's spectral theorem.

The physical sector is expressed in the coordinate chart of the full basis, not an arbitrary subspace of it. Product measure on the spatial variables and counting measure on the two spins enter the compression and mass readout. In this chart the antisymmetry constraint and normalization are equivalent to the corresponding finite-coefficient conditions. Tested against actual spatial wavefunctions, the bare Fourier mode contributes only from distinct slots; the two one-particle Gaussian factors give its total screening factor. Absolute convergence is proved after projection. The projected interaction is formulated by testing the zero-mean Fourier cutoffs and taking their limit. This does not assert pointwise convergence of the unprojected Fourier series, or construct an unprojected Coulomb operator/domain.

## Statements and replay

The principal result is `LLLCharge.literal_square_torus_filling_one_all_spin_activation`. It chooses the physical side length and lattice mesh from the positive flux, proves the required eventual aspect conditions, and derives the chart integrability directly from Gaussian periodization. It has no additional chart-integrability, pair-form identification, or charge-gap hypothesis. The two statements `LLLCharge.actual_fermion_sector_in_perice_complete_basis` and `LLLCharge.actual_spatial_fourier_chart` document the coordinate and interaction identifications. The latter explicitly proves the convergence of spatial Fourier cutoffs and preserves the state norm.

Use Lean 4.24.0, the compiled Mathlib packages from the lockfile, and a clone of this public repository that includes the source revision pinned in `verify.sh`.

```bash
bash verify.sh /path/to/.lake/packages /path/to/Research
```

The runner checks source digests, rebuilds the exact cited public providers and the new modules in dependency order in a temporary directory, and audits the declarations. The new proof modules were checked in native sessions with prepared exact provider artifacts; this is not a claim that a separate cold replay of all provider sources has been run.
