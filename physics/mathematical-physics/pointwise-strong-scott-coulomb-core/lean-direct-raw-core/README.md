# Tagged Caccioppoli, uncut Laplacian graph and direct raw-data Strong Scott comparison

This source-only Lean package extends the three preceding formalizations of the [paper](../pointwise-strong-scott-coulomb-core.pdf): [local estimates](../lean/README.md), [tagged Fourier](../lean-tagged-fourier/README.md), and [Hardy and force estimates](../lean-hardy-force/README.md).

From a strong L² negative-Laplacian graph on the full tagged space, smooth compact integration by parts and completeness give coordinate gradient convergence. The cutoff product rule produces the actual nested cutoff graph. Translated vector-valued Hardy and the nonnegative nuclear charges give a nuclear attraction bound with constant 4 times the squared sum of the charges. Positivity and Young's inequality give the localized Caccioppoli estimate. The nested derivative support yields the squared three-term force estimate, with coefficients 3, 12, and 3, without separately assuming the cutoff gradient or force bounds. Compact support transfers convergence of both the cutoff field and its graph Laplacian from L² to L¹.

The direct raw-data comparison starts from the B4 L¹ density comparison and model mass. Nonnegativity yields the B1 restricted error and the local mass bound. The inner and outer scaled estimates feed the earlier Fourier-to-Hölder chain, proving the same conditional relative rate η = min(1/280, ε/21) and eventual positivity.

The actual physical many-electron Hamiltonian and its domain/uncut graph, scaled physical equation, positive spectator offset and truncation limits, physical product/slice relation and tagged L² repulsion membership, fixed smooth nested cutoff geometry and bounds, Ivrii/Thomas–Fermi B4 raw estimates, model mass/center bounds, inner physical model cell, and physical a.e. density and continuous B1 identifications remain explicit inputs. The package does not assert an unconditional formalization of the full physical Hamiltonian, Coulomb PDE or paper.

Key source files include [ScottDerivedGradientGraph.lean](ScottDerivedGradientGraph.lean), [ScottCutoffLaplacianProduct.lean](ScottCutoffLaplacianProduct.lean), [ScottLocalCaccioppoliEnergy.lean](ScottLocalCaccioppoliEnergy.lean), [ScottInnerForceEstimate.lean](ScottInnerForceEstimate.lean), [ScottUncutGraphL1Bridge.lean](ScottUncutGraphL1Bridge.lean), [ScottRawPhysicalMass.lean](ScottRawPhysicalMass.lean), and the final two declarations in [ScottGrowingCoreDirectRaw.lean](ScottGrowingCoreDirectRaw.lean), `ScottFourier.actual_growing_core_strong_scott_relative_direct_raw` and `ScottFourier.actual_growing_core_positive_relative_direct_raw`.

## Replay

The complete [source order](source-order.txt) has 53 modules, including 32 exactly pinned shared modules from the three preceding packages (4 + 15 + 13), and 21 additional sources. Shared modules are referenced by path in [shared-sources.tsv](shared-sources.tsv), not duplicated.

Use Python 3, Git, the committed Lean 4.24.0 toolchain, and pinned Mathlib revision `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. In this directory:

```sh
lake exe cache get
python3 replay.py
```

The runner verifies source hashes, exact package revisions, 137 named toolchain modules and 2,619 dependency source fingerprints. In a fresh isolated workspace it uses trusted pinned cached stock objects and rebuilds `Mathlib.Analysis.Calculus.LineDeriv.Basic` and `Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts` from pinned source (and any other missing objects). Use `--source-only-stock` for a fully source-built dependency replay, `--packages PATH` for an existing read-only pinned checkout, or `--cache-overlay PATH` for a trusted object tree. Default per-process memory limit: 6144 MB; sequential replay.

[SHA256SUMS](SHA256SUMS) pins the package inputs; [audited-declarations.tsv](audited-declarations.tsv) lists all 128 distinct reported declaration audits; [verification.json](verification.json) records verified scope and toolchain. Every audited declaration depends only on `propext`, `Classical.choice`, and `Quot.sound`.
