# Neutral Fröhlich stability on the physical momentum form domain

This source supplement verifies the first inequality of Theorem 1 of the [paper](../fermionic-frohlich-critical-neutral-stability.pdf) for arbitrary finite N ≥ 1 at exactly U = 2α, α > 0 and positive integer spin multiplicity q. The terminal declarations are

- [`actual_neutral_frohlich_full_momentum_unconditional`](FrohlichActualUnconditionalNeutral.lean), and
- [`actual_neutral_frohlich_normalized_momentum_unconditional`](FrohlichActualUnconditionalNeutral.lean).

On normalized antisymmetric electronic and symmetric bosonic Fock states, including arbitrarily many Fock sectors, the full weak-electronic-H¹ plus phonon-number momentum quadratic form satisfies

```
H ≥ (1/2) T − C(q)(α + α²) N.
```

The [ordinary mixed-state finite-spin kinetic Lieb–Thirring theorem](FrohlichActualOrdinarySpinLT.lean) is proved here rather than assumed. The proof constructs the universal strictly positive nonsharp constant from an explicit unit-mass kernel g on R³, with M = ∫g², as KL = [32(4M)^(2/3) log 2]⁻¹. It establishes the actual density-power integrability, uses rank-one Pauli orthogonality and real-space central differences to compare the actual physical particle kinetic energy with density, and inserts the result into the preceding [physical form theorem](NativeFockR203.lean).

The first inequality of Theorem 1 holds on the actual closed UV-free physical weak electronic H¹ plus phonon number momentum form domain, at exactly U = 2α, with a uniform positive nonsharp kinetic Lieb–Thirring constant constructed for the actual mixed-state finite-spin probe space. No external Lieb–Thirring hypothesis remains. The proof uses the explicit normalized even compact tent kernel, literal rank-one Pauli occupation, real-space central differences, physical direction energy, exact marginal scaling, and actual density power integrability. The model assumptions are finite nonempty electron set, q > 0, α > 0, membership in the physical Fock form domain, and normalization for the normalized estimate. Thermodynamic limit, spectral Hamiltonian identification and separate strong-resolvent UV-cutoff construction remain unformalized; the sharp kinetic Lieb–Thirring constant is not claimed. Earlier partial cancellation proof remains unchanged.

## Replay

This closure deliberately reuses 422 exact shared project source modules in the [London physical variational supplement](../../uniform-exact-london-law/lean-physical-london-law/README.md), included in the same repository. There are 676 proof modules in this source closure, comprising 254 local proof sources and the shared 422 London sources; the additional earlier terminal audit source is not counted as a proof module. The [manifest](MANIFEST-FULL-PROOF.json) pins relative source paths, SHA-256 hashes, dependency order and 1182 distinct printed declarations using only standard Lean axioms. The previous 655-module closure and 1142 reports were replayed natively on 26 December 2026. The 21-module, 40-report LT supplement passed a fresh native replay on 27 December 2026, with previous exact project sources and objects rehashed before and after compilation and every new object and interface byte-identical to the development compilation. See the [verification record](VERIFICATION-ORDINARY-SPIN-LT.json). This is a dependency count, not a count of new results; the combined 676 modules were not all rebuilt simultaneously from scratch.

The principal theorem underwent independent mathematical and read-only native-evidence review before this package was prepared. The clean staging replay is not a second independent reviewer run. With the pinned Lean 4.24.0 toolchain, Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` and locked dependencies and cache already prepared (for example, using `lake exe cache get`):

```sh
python3 replay_full_proof.py --check
lake env python3 replay_full_proof.py
```

Run from this directory in the same repository checkout as the linked London supplement. The script builds in dependency order in a fresh temporary directory, verifying source hashes, toolchain, dependency revisions and axiom logs without relying on old project binaries. See [dependency notices](DEPENDENCY-NOTICES.md).
