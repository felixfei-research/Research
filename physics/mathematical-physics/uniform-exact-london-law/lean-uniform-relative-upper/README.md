# Uniform London upper bound from local physical form data

This Lean package verifies the **upper half** of the relative energy estimate in
[the original manuscript](https://github.com/felixfei-research/Research/blob/9f4dae596c9046f32a2a7a1006a4350299279135/physics/mathematical-physics/uniform-exact-london-law/proof.md)
(blob `27aaa49c2d8e843b3868eae320d62e2ab7bee4b1`), sections “A bounded grouping of the nuclei”
and “A correlated trial giving the uniform upper bound.” It proves a conditional
variational theorem, not an unconditional construction of the physical Hamiltonian.

`LondonUniform.uniform_relative_london_upper` proves: for every tolerance
ε > 0 there is one R₀ > 0 such that every finite configuration of at least two
sites with distances at least R ≥ R₀, and every admissible spin sector in the
supplied model, satisfy
`groundEnergy + N/2 ≤ -(C₆ - ε) * W₆`.
Here `W₆` is the actual sorted-edge sum of inverse sixth powers of the Euclidean
distances. There is no comparable-spacing assumption or upper bound on N.
The theorem obtains its threshold before choosing the configuration or its sector.

## What is supplied

The explicit `provide` hypothesis constructs local data uniformly for any
fixed group-size cap and calibration tolerance, at sufficiently large spacing.
It provides the following physical inputs, not a local or global energy inequality:

- The real local Hilbert/form and coordinate realizations, parity invariance,
  ground-state normalization, the Newton ground-mean identity, pointwise pair
  support and the exact neutral Coulomb form readout. One-body and mixed pair
  Taylor errors must already have the stated local size.
- The positive hydrogen-pair form's inverse-source identity, its coefficient
  pairing, and concrete compact trial form-accuracy and source/cost readouts.
  The positive-form difference then gives the required variational calibration
  in Lean; the hydrogen odd gap, operator/domain construction, existence of
  this approximation and uniform rotated cutoff realization are physical inputs.
- The local site-density corrections with zero-mass, evenness and
  second-moment data. A separate theorem proves the finite parity trace
  cancellation and the normalization formula; the headline uses the
  normalized signed differences in the exact single-copy tensor energy
  readout. The physical identification of this readout with Newton-reduced
  cross-group Coulomb integrals is supplied. The pointwise fourth-order
  Taylor remainder and its integrability are supplied, not a bound on the
  integrated interaction.
- Exponentially small individual atomic cutoff form errors. The weighted sum
  comparison with W₆ is derived.
- A finite orbit of normalized disjoint copies of the localized product, the
  signature weights, cross-copy Hilbert and local-form orthogonality, the exact
  single-copy tensor energy decomposition, and membership of the signed sum in
  the physical spin/form sector. Lean constructs the normalized sum, proves
  exact energy preservation, and uses the supplied sector Rayleigh principle.
  The continuum locality/spin realization and the one-copy tensor energy
  readout are not constructed here.

Lean derives the bounded grouping, retained pair weight, within-group
normalized correlated trial estimate, signed-marginal bounds, integrated
multipole cancellation, uniform cross-group row summation, and uniform
relative error. It does not prove the matching lower bound, identify the
Hamiltonian from continuum definitions, or prove the full London law.

## Prepared replay

Use official Lean 4.24.0 (compiler commit `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`)
and a trusted prepared `.lake/packages` cache for the exact package revisions
in `lake-manifest.json`, including Mathlib
`f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. A prepared cache contains compatible
dependency oleans; the verifier does not download or rebuild Mathlib. With the
official Lean binary on PATH run `bash verify.sh /path/to/.lake/packages`.
The verifier checks exact local bytes, package revisions and tracked-source
cleanliness, rebuilds the 24 local modules in a fresh temporary directory,
and audits thirteen named results. No cache is modified.
