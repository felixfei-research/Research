# Local mass to relative pointwise Strong Scott estimates and positivity

This source-only Lean supplement to the [paper](../pointwise-strong-scott-coulomb-core.pdf) verifies the deterministic local-estimate-to-pointwise step of the main theorem. The actual Euclidean 3D ball-volume and Hölder interpolation yield a seventh-root bound. The source proves the inner four-term scale bound and outer optimized scale, normalizes by the physical model's center density from the raw model lower estimate, and obtains the relative ratio bound with exponent η = min(1/280, ε/21), uniformly on the stated core from the raw local estimates. It also proves eventual positivity.

The actual many-electron Schrödinger and tagged-coordinate Hilbert H²/Fourier-Plancherel/Hölder estimate, Ivrii test bounds and their physical hypotheses, hydrogenic and Thomas–Fermi local comparison and model lower bound remain external. The physical local assumptions are given explicitly; the final relative error exponent and positivity conclusion are not assumed. This is not an unconditional full proof of the Coulomb PDE or entire paper.

Key declarations in [ScottActualRawCellBridge.lean](ScottActualRawCellBridge.lean):

- `ScottActual.actual_growing_core_strong_scott_relative_raw`
- `ScottActual.actual_growing_core_positive_relative_raw`

The earlier supporting source files [SmoothedCoulombJets.lean](SmoothedCoulombJets.lean), [RepulsionLimit.lean](RepulsionLimit.lean), [RadialFourierIntegral.lean](RadialFourierIntegral.lean), [TaggedEnergyEstimate.lean](TaggedEnergyEstimate.lean) and [ScottCutAudit.lean](ScottCutAudit.lean) are preserved. Their previous native checks are recorded in [native-audit.json](native-audit.json). Those earlier supporting results verify smoothed Coulomb derivatives, fixed-system singular repulsion convergence, radial Fourier integrals and tagged energy inequalities with explicit pairing inputs. They are separate from the new raw-cell bridge and do not establish the ambient Hilbert Fourier estimate.

## Replay

Use Python 3, Git, the committed Lean 4.24.0 toolchain and Lake lockfile, and pinned Mathlib revision `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. From this directory:

```sh
lake exe cache get
python3 replay.py
```

The complete new proof check uses [source-order.txt](source-order.txt) (4 modules). The runner checks the pinned inputs, package revisions, dependency source fingerprints, and the named core toolchain modules, then replays all source-ordered proof modules in an isolated workspace. It uses a trusted cache from the pinned Mathlib checkout or builds missing stock objects from exact pinned sources; no stock cache gap was needed in the successful native check. For a cache-independent check use `python3 replay.py --source-only-stock`; this can take considerably longer. An existing read-only pinned checkout can be supplied by `--packages PATH`, a trusted object overlay by `--cache-overlay PATH`. The default per-process Lean memory limit is 6144 MB and replay is sequential.

[SHA256SUMS](SHA256SUMS) pins the source and replay inputs. [audited-declarations.tsv](audited-declarations.tsv) lists the 22 explicit distinct declarations checked by the new replay; [verification.json](verification.json) records its scope and versions. All explicit audits use only standard axioms `propext`, `Classical.choice` and `Quot.sound`.
