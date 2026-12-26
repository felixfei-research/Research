# Normalized Lamperti spectral product tails and strict rate comparison

This source-only Lean supplement to the [paper](../integrated-fbm-strict-persistence.pdf) verifies the analytic spectral mechanism for integrated fractional Brownian motion, not ordinary fractional Brownian motion. It proves the actual normalized Euler-product tails for every real integration parameter κ > 0 and Hurst index 0 < H < 1, with exponent −1 − 2κ and positive two-sided constants. The proof uses the Euler sine product on the imaginary axis, the exact shift recurrence, log-convexity and adjacent integer secant bounds. The uniform strict spectral dilation and final strict fractional-order and complementary-H rate comparisons follow from this tail theorem rather than assuming a Stirling-type tail bound.

The stochastic interfaces `GaussianPersistenceInput`, `MolchanRateInput` and `IntegratedWallInput` remain explicit: the FFM comparison, actual Gaussian-process spectrum and scaling identification, Molchan rate identity, and strict/weak wall statements are external. The package proves the spectral comparison and its implications relative to these inputs, not an unconditional construction of the physical process or a proof of the exact tail prefactor or quarter-pair appendix.

Key declarations include `IntegratedFBM.actual_stirling_tails_of_euler_product` and the endpoint declarations in [IntegratedFBMActualTailReal.lean](IntegratedFBMActualTailReal.lean).

The earlier independent [ComplementaryLampertiDilation.lean](ComplementaryLampertiDilation.lean) and its Lake default target are preserved; that older result assumes local remainders and tail bounds. The new source-order replay is a separate proof and does not import the historical module with overlapping names.

## Replay

Use Python 3, Git, the committed Lean 4.24.0 toolchain and Lake lockfile, and pinned Mathlib revision `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. From this directory:

```sh
lake exe cache get
python3 replay.py
```

The complete new proof check uses [source-order.txt](source-order.txt) (11 modules). The runner checks the pinned inputs, package revisions, dependency source fingerprints, and the named core toolchain modules, then replays all source-ordered proof modules in an isolated workspace. It uses a trusted cache from the pinned Mathlib checkout or builds missing stock objects from exact pinned sources; the EulerSineProd dependency is always source-built. For a cache-independent check use `python3 replay.py --source-only-stock`; this can take considerably longer. An existing read-only pinned checkout can be supplied by `--packages PATH`, a trusted object overlay by `--cache-overlay PATH`. The default per-process Lean memory limit is 6144 MB and replay is sequential.

[SHA256SUMS](SHA256SUMS) pins the source and replay inputs. [audited-declarations.tsv](audited-declarations.tsv) lists the 48 explicit distinct declarations checked by the new replay; [verification.json](verification.json) records its scope and versions. All explicit audits use only standard axioms `propext`, `Classical.choice` and `Quot.sound`.
