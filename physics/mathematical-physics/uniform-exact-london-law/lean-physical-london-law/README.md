# Uniform two-sided London law on the physical weak H¹ domain

This source supplement verifies the two-sided variational estimate of Theorem 1 of the [paper](../proof.pdf) for neutral arrays of N ≥ 2 clamped unit nuclei in three dimensions. On the actual antisymmetric two-spin distributional weak H¹ domain with the literal Coulomb energy, the terminal declarations

- [`actual_london_global_uniform_C6_weak_two_sided`](LondonActualGlobalWeakTwoSided.lean),
- [`actual_london_global_uniform_total_spin_London_law`](LondonActualGlobalTotalSpinLondonLaw.lean), and
- [`actual_london_global_uniform_unrestricted_London_law`](LondonActualGlobalTotalSpinLondonLaw.lean)

establish that, for every τ > 0, one separation threshold is available before choosing the finite count, geometry, and nonempty permitted total-spin sector. The unrestricted and sector-restricted variational infima satisfy

```
|E₀ + N/2 + C₆ W₆| ≤ τ W₆
```

with W₆ the actual sum of inverse sixth powers of the pair distances. The energy is the spin-summed kinetic form with coefficient 1/2 and the literal neutral Coulomb potential, integrated in normalized Lebesgue measure. The source constructs the compact trial states, proves the uniform relative upper and lower estimates, and passes to the weak form domain through actual density, singular-form continuity, and spin-symmetry preservation.

The coefficient is defined by the canonical form-space inverse pairing in the proof. The conventional separate self-adjoint spectral-bottom/operator-resolvent identification and a numerical value of C₆ are not kernel-checked by this supplement. It does not claim N = 1, nuclear dynamics, arbitrary charges, the three-body Axilrod–Teller–Muto result, or an additional research result. Earlier partial London packages remain available.

## Replay

The [dependency-closed source manifest](MANIFEST-FULL-PROOF.json) specifies 432 project modules, the complete topological source order, source SHA-256 hashes and the actual named axiom reports. The exact terminal dependency closure completed a clean native replay on 26 December 2026 with 788 distinct printed declarations using only standard Lean axioms (788 distinct-per-module report entries). This closure count is not a count of new results. The main variational theorem underwent independent mathematical and read-only native-evidence review before this source package was prepared; the earlier historical evidence count includes additional auxiliary modules. The current clean replay is not claimed as a second independent reviewer run.

The existing pinned Lean 4.24.0 toolchain and Mathlib commit `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` are required. Once the locked dependencies and their build cache have already been prepared (for example, using `lake exe cache get`), run from this directory:

```sh
python3 replay_full_proof.py --check
lake env python3 replay_full_proof.py
```

The script checks the exact source set, standard axioms, toolchain and dependency revisions. It constructs fresh project objects in a temporary directory without relying on old project binaries or modifying the dependency cache. See [dependency notices](DEPENDENCY-NOTICES.md).
