# Actual Hilbert Fourier, tagged graph and relative pointwise Strong Scott comparison

This source-only Lean package extends the [earlier local-estimates package](../lean/README.md) for the [paper](../pointwise-strong-scott-coulomb-core.pdf). It derives, rather than assumes, the three-dimensional Hilbert-valued Fourier–Plancherel identity for integrable square-integrable tags, almost-everywhere inversion when the Fourier transform is integrable, the negative Laplacian multiplier via smooth compactly supported graph approximation, and canonical-to-radian Fourier normalization. The actual spectral synthesis and weighted L² estimates yield a local Hölder density bound. The growing-core comparison then gives the relative rate η = min(1/280, ε/21) and eventual positivity from explicit physical input inequalities. The package also proves nonnegative real spectator pairings for bounded positive operators and approximating positive graph truncations.

The underlying physical Hamiltonian domains and antisymmetry, spectator offset positivity and existence of its truncations, smooth compact graph approximation, and local tag mass and second-derivative energy estimates remain inputs. The physical continuous density representative and a.e. identification, Ivrii and Thomas–Fermi L¹ errors and model center bounds are also explicit inputs. The package does not derive the full many-electron Coulomb PDE or smoothed-repulsion pairing and is not an unconditional full formalization of the paper.

Key declarations:

- [ScottActualPlancherel.lean](ScottActualPlancherel.lean): `ScottFourier.actual_hilbert_plancherel`.
- [ScottActualFourierInversionL2.lean](ScottActualFourierInversionL2.lean): `ScottFourier.actual_hilbert_fourier_inversion_ae`.
- [ScottFourierLaplacian.lean](ScottFourierLaplacian.lean): `ScottFourier.actual_weak_fourier_negLap`.
- [ScottPhysicalFourierBridge.lean](ScottPhysicalFourierBridge.lean): `ScottFourier.radian_actual_spectral_data`.
- [ScottTagGrowingCore.lean](ScottTagGrowingCore.lean): `ScottFourier.actual_growing_core_strong_scott_relative_tag` and `ScottFourier.actual_growing_core_positive_relative_tag`.
- [ScottPositiveSpectatorPair.lean](ScottPositiveSpectatorPair.lean): `ScottFourier.positive_bounded_spectator_pair` and `ScottFourier.positive_spectator_pair_graph`.

## Replay

Use Python 3, Git, the committed Lean 4.24.0 toolchain, and pinned Mathlib revision `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. From this directory:

```sh
lake exe cache get
python3 replay.py
```

The [source order](source-order.txt) lists 19 modules, including four exact previously public modules in the sibling directory [lean](../lean/README.md). The four shared sources are pinned by [shared-sources.tsv](shared-sources.tsv) and are not duplicated. The runner copies all 19 verified sources into a fresh isolated workspace; it verifies the pinned package revisions, source fingerprints, named toolchain modules and exact 67-declaration audit list. It uses a trusted pinned package cache and builds two specified dependencies, `Mathlib.Analysis.Calculus.LineDeriv.Basic` and `Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts`, directly from their pinned source, rebuilding other missing objects if necessary. Use `--source-only-stock` for a fully source-built dependency replay (considerably slower), `--packages PATH` for an existing read-only pinned checkout, or `--cache-overlay PATH` for a trusted object tree. The default per-process memory limit is 6144 MB and replay is sequential.

[SHA256SUMS](SHA256SUMS) pins the package inputs, and [audited-declarations.tsv](audited-declarations.tsv) lists the 67 distinct declarations checked by the replay. [verification.json](verification.json) records the exact scope and toolchain. Every audited declaration uses only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.
