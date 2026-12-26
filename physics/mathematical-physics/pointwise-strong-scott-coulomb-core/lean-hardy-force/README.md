# Coulomb repulsion pairing, translated Hardy and force-based Strong Scott comparison

This source-only Lean package extends the [tagged Fourier package](../lean-tagged-fourier/README.md) and [local-estimates package](../lean/README.md) for the [paper](../pointwise-strong-scott-coulomb-core.pdf). It proves an integration-by-parts identity for actual Hilbert-valued tags, the superharmonicity of the smooth Coulomb potential, and nonnegative singular repulsive pairing by finite-center product integration and strong graph limits. It also proves a translated Hardy inequality with constant 4 for actual measurable moving centers and finite-system product-space repulsive multiplication membership in L². Combining these facts with the previous positive spectator pairing gives the tagged negative Laplacian energy estimate from the physical force equation. The shared Fourier and interpolation chain gives the same conditional growing-core relative pointwise rate η = min(1/280, ε/21) and eventual positivity.

The final endpoint retains explicit physical assumptions: the finite-system Hamiltonian and its positive offset/spectator graph truncations, smooth compact graph approximation, actual tag-space repulsion membership and a.e. slice identification, the physical tagged equation, uniform local mass and force estimates (including physical nuclear attraction Hardy and cutoff Caccioppoli), model tag cells and local center bounds, the Ivrii and Thomas–Fermi L¹ estimates and a.e. physical density identification. The new finite-system Hardy theorem does not by itself give the required uniform force estimates. This package is not an unconditional formalization of the entire many-electron Coulomb PDE or of the paper.

Key declarations:

- [ScottActualCoulombPotential.lean](ScottActualCoulombPotential.lean): `ScottFourier.actual_smoothedCoulomb_laplacian`.
- [ScottActualCoulombRepulsionLimit.lean](ScottActualCoulombRepulsionLimit.lean): `ScottFourier.actual_singular_repulsive_pair_graph`.
- [ScottActualSingularHardy.lean](ScottActualSingularHardy.lean): `ScottFourier.actual_singular_hardy_graph`, `ScottFourier.actual_finite_repulsion_memLp`.
- [ScottPhysicalRepulsionEnergy.lean](ScottPhysicalRepulsionEnergy.lean): `ScottFourier.actual_physical_tag_force_energy`.
- [ScottGrowingCoreHardyForce.lean](ScottGrowingCoreHardyForce.lean): `ScottFourier.actual_growing_core_strong_scott_relative_hardy_force`, `ScottFourier.actual_growing_core_positive_relative_hardy_force`.

## Replay

Use Python 3, Git, the committed Lean 4.24.0 toolchain, and pinned Mathlib revision `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. From this directory:

```sh
lake exe cache get
python3 replay.py
```

The [source order](source-order.txt) lists 32 modules, including four exactly pinned sources from the sibling [lean](../lean/README.md) directory and fifteen exactly pinned sources from [lean-tagged-fourier](../lean-tagged-fourier/README.md). These 19 shared sources are not duplicated. The [shared-sources.tsv](shared-sources.tsv) records their project-relative paths and SHA256. There are 13 additional source modules here.

The runner verifies source hashes, exact package revisions, source fingerprints, 137 named toolchain modules, and the exact 95 distinct declaration audits. In a fresh isolated workspace it uses trusted pinned cached stock objects and rebuilds `Mathlib.Analysis.Calculus.LineDeriv.Basic` and `Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts` from pinned source (and any other missing objects). Use `--source-only-stock` for a fully source-built dependency replay, `--packages PATH` for an existing read-only pinned checkout, or `--cache-overlay PATH` for a trusted object tree. The default per-process memory limit is 6144 MB and replay is sequential.

[SHA256SUMS](SHA256SUMS) pins the package inputs, [audited-declarations.tsv](audited-declarations.tsv) lists the exact audited declarations and [verification.json](verification.json) describes the verified scope and toolchain. All audited declarations depend only on `propext`, `Classical.choice` and `Quot.sound`.
