# Neutral Fröhlich stability on the physical momentum form domain

This source supplement verifies the first inequality of Theorem 1 of the [paper](../fermionic-frohlich-critical-neutral-stability.pdf) for arbitrary finite N ≥ 1 at exactly U = 2α, α > 0 and positive integer spin multiplicity q. The [terminal declarations](NativeFockR203.lean) `actual_neutral_frohlich_full_momentum_form` and `actual_neutral_frohlich_normalized_momentum_form` establish the full weak-electronic-H¹ plus phonon-number momentum quadratic form lower bound

```
H ≥ (1/2) T − C(q)(α + α²) N
```

on normalized antisymmetric electronic and symmetric bosonic Fock states, including arbitrarily many Fock sectors. The usual nonsharp ordinary finite-spin mixed-state kinetic Lieb–Thirring inequality is a single explicit external mathematical premise in the exact slice/probe interface (`OrdinaryMixedStateSpinLT`); it has not been constructed by this Lean proof. Given a positive nonsharp constant, the formal bound is independent of particle count and α. This premise is a theorem-level hypothesis, not a new kernel axiom.

The proof verifies the actual electron weak derivative and Fock number domain, the standard normalized unitary Fourier transform and its inverse, weak domain equivalence, the Coulomb distribution Fourier kernel with its physical coefficient, interaction across adjacent Fock sectors, integrated kinetic and repulsion forms, and equality of the actual closed momentum and position forms. It does not formalize the paper's separate strong-resolvent UV-cutoff construction, spectral bottom identification, thermodynamic subadditivity or limiting energy, or the stated extension to U > 2α. Earlier partial cancellation proof remains unchanged.

## Replay

This closure deliberately reuses 422 exact shared project source modules in the [London physical variational supplement](../../uniform-exact-london-law/lean-physical-london-law/README.md), included in the same repository. There are 655 proof modules in this complete dependency closure, comprising 233 local proof sources and the shared 422 London sources; the additional terminal audit source is not counted as a proof module. The [manifest](MANIFEST-FULL-PROOF.json) pins the relative source paths, SHA-256 hashes, correct dependency order and actual named axiom reports. The source closure and terminal audit completed a clean native replay on 26 December 2026 with 1142 distinct printed declarations using only standard Lean axioms (1142 distinct-per-module report entries). This is a dependency count, not a count of new results; the external kinetic inequality premise remains.

The principal theorem underwent independent mathematical and read-only native-evidence review before this package was prepared. The clean staging replay is not a second independent reviewer run. With the pinned Lean 4.24.0 toolchain, Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` and locked dependencies and cache already prepared (for example, using `lake exe cache get`):

```sh
python3 replay_full_proof.py --check
lake env python3 replay_full_proof.py
```

Run from this directory in the same repository checkout as the linked London supplement. The script builds in dependency order in a fresh temporary directory, verifying source hashes, toolchain, dependency revisions and axiom logs without relying on old project binaries. See [dependency notices](DEPENDENCY-NOTICES.md).
