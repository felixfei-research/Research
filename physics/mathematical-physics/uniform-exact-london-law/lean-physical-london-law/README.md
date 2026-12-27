# Uniform two-sided London law for the physical self-adjoint many-body Hamiltonian

This source supplement verifies the original uniform two-sided estimate of Theorem 1 of the [paper](../proof.pdf) for neutral arrays of N ≥ 2 clamped unit nuclei in three dimensions. The terminal declarations are

- [`actual_london_global_uniform_total_spin_spectral_London_law`](LondonActualGlobalSpectralLondonLaw.lean), and
- [`actual_london_global_uniform_unrestricted_spectral_London_law`](LondonActualGlobalSpectralLondonLaw.lean).

For every τ > 0, one minimum-separation threshold is chosen before the finite count, geometry, and permitted nonempty total-spin sector. The physical spectral energies obey

```
|E_N + N/2 + C₆ W₆| ≤ τ W₆
```

where W₆ is the actual sum of inverse sixth powers of the pair distances. See [physical many-body Hamiltonian and spectral bottom](LondonActualManyBodyHamiltonian.lean), [final spectral London theorems](LondonActualGlobalSpectralLondonLaw.lean), [complex two-atom coefficient](LondonActualComplexC6Operator.lean) and the earlier [physical weak H¹ variational proof](LondonActualGlobalTotalSpinLondonLaw.lean).

The completed source verifies the original uniform two-sided London law on the canonical self-adjoint physical complex L² neutral many-body Hamiltonian, with the actual real-resolvent spectral infimum and the actual complex odd-odd two-atom self-adjoint operator inverse paired with the physical dipole source as C₆. The physical shifted Coulomb energy completion, distributional weak-gradient readouts, non-ghost property, continuous dense injection into the actual closed fermion and spin L² sector, canonical self-adjoint form graph, and exact removal of the scalar shift are established. The real-resolvent spectral infimum agrees with the physical weak H¹ Rayleigh value. The final declarations retain a common separation threshold before choosing the finite N ≥ 2, configuration, and permitted nonempty total-spin sector, and also cover the unrestricted sector. The spectrum here is defined by nonexistence of a bounded full graph inverse for real shifts; the general theorem excluding nonreal spectrum of complex self-adjoint operators is not separately formalized. No additional equivalence of the complete form-domain set with every possible weak representative, strong differential domain characterization, numerical evaluation of C₆, or finite-spin eigenvalue enumeration is claimed. This does not claim N = 1, nuclear dynamics, arbitrary charges, the three-body Axilrod–Teller–Muto result, or an additional research result. Earlier partial packages remain available.

## Replay

The [dependency-closed source manifest](MANIFEST-FULL-PROOF.json) specifies 458 modules, their complete topological order, source SHA-256 hashes and 856 distinct printed declaration reports. The original 432-module, 788-report variational proof was replayed on 26 December 2026. The subsequent 13-module, 41-report operator supplement and this 13-module, 27-report physical Hamiltonian supplement passed fresh native replays on 27 December. Earlier source/object/log identities were revalidated before and after compilation, and all new compiled objects and interfaces matched the corresponding author compilations byte-for-byte. All reports use only standard Lean axioms. This is a source closure, not a count of new results or a claim that all 458 modules were rebuilt from scratch simultaneously. See the [physical spectral verification record](VERIFICATION-PHYSICAL-HAMILTONIAN.json) and [prior operator verification record](VERIFICATION-OPERATOR-SUPPLEMENT.json).

The existing pinned Lean 4.24.0 toolchain and Mathlib commit `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` are required. Once the locked dependencies and their build cache have already been prepared (for example, using `lake exe cache get`), run from this directory:

```sh
python3 replay_full_proof.py --check
lake env python3 replay_full_proof.py
```

The script checks the exact source set, standard axioms, toolchain and dependency revisions. It constructs fresh project objects in a temporary directory without relying on old project binaries or modifying the dependency cache. See [dependency notices](DEPENDENCY-NOTICES.md).
