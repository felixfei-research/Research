# Uniform two-sided London law with the physical complex two-atom operator coefficient

This source supplement verifies the two-sided variational estimate of Theorem 1 of the [paper](../proof.pdf) for neutral arrays of N ≥ 2 clamped unit nuclei in three dimensions. On the actual antisymmetric two-spin distributional weak H¹ domain with the literal Coulomb energy, the terminal declarations

- [`actual_london_global_uniform_C6_weak_two_sided`](LondonActualGlobalWeakTwoSided.lean),
- [`actual_london_global_uniform_total_spin_London_law`](LondonActualGlobalTotalSpinLondonLaw.lean), and
- [`actual_london_global_uniform_unrestricted_London_law`](LondonActualGlobalTotalSpinLondonLaw.lean)

establish that, for every τ > 0, one separation threshold is available before choosing the finite count, geometry, and nonempty permitted total-spin sector. The unrestricted and sector-restricted variational infima satisfy

```
|E₀ + N/2 + C₆ W₆| ≤ τ W₆
```

with W₆ the actual sum of inverse sixth powers of the pair distances. The energy is the spin-summed kinetic form with coefficient 1/2 and the literal neutral Coulomb potential, integrated in normalized Lebesgue measure. The source constructs the compact trial states, proves the uniform relative upper and lower estimates, and passes to the weak form domain through actual density, singular-form continuity, and spin-symmetry preservation.

The canonical C₆ is identified with the actual complex self-adjoint shifted two-atom Coulomb operator inverse paired with the literal physical dipole source in the odd-odd L² sector. The operator coefficient occurs directly in the unrestricted and each permitted total-spin uniform two-sided variational London theorems. The compact physical spin core has the same Rayleigh infimum as the weak H¹ domain, and the explicitly shifted finite many-body Coulomb form is coercive on the compact core. A general positive closed form theorem identifies its sharp Rayleigh value with the real spectral bottom of the associated self-adjoint operator, via the bounded graph-inverse definition of a real resolvent. The full many-body physical Hilbert-form completion, dense injective embedding into the constrained complex L² sector, and unshifted Hamiltonian spectral-bottom identification are not established in this supplement. The numerical value of C₆ is not certified. See [physical complex C₆ operator](LondonActualComplexC6Operator.lean), [uniform London law with that coefficient](LondonActualGlobalOperatorC6LondonLaw.lean), [compact physical Rayleigh infimum](LondonActualGlobalCompactRayleigh.lean), and [form spectral bottom](LondonFormSpectralBottom.lean). It does not claim N = 1, nuclear dynamics, arbitrary charges, the three-body Axilrod–Teller–Muto result, or an additional research result. Earlier partial London packages remain available.

## Replay

The [dependency-closed source manifest](MANIFEST-FULL-PROOF.json) specifies 445 modules, their complete topological order, source SHA-256 hashes and 829 distinct printed declaration reports. The original 432-module, 788-report variational proof was replayed on 26 December 2026. Thirteen added modules and 41 new reports passed a fresh native replay on 27 December: earlier source/object/log identities were revalidated before and after compilation, and all 13 new compiled objects and interfaces matched the author compilation byte-for-byte. All named reports use only standard Lean axioms. The combined count is a source closure, not a count of new results, and is not a claim that all 445 modules were recompiled from scratch in the second run. See [verification record](VERIFICATION-OPERATOR-SUPPLEMENT.json).

The existing pinned Lean 4.24.0 toolchain and Mathlib commit `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` are required. Once the locked dependencies and their build cache have already been prepared (for example, using `lake exe cache get`), run from this directory:

```sh
python3 replay_full_proof.py --check
lake env python3 replay_full_proof.py
```

The script checks the exact source set, standard axioms, toolchain and dependency revisions. It constructs fresh project objects in a temporary directory without relying on old project binaries or modifying the dependency cache. See [dependency notices](DEPENDENCY-NOTICES.md).
