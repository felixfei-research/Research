# Neutral Fröhlich stability and separated physical Fock cluster factorization

This source supplement verifies the first inequality of Theorem 1 of the [paper](../fermionic-frohlich-critical-neutral-stability.pdf) for arbitrary finite N ≥ 1 at exactly U = 2α, α > 0 and positive integer spin multiplicity q. The canonical physical self-adjoint Hamiltonian on the full infinite Fock space is constructed explicitly. Main terminal declarations:

- [`actual_neutral_Frohlich_selfadjoint`](FrohlichActualNeutralHamiltonian.lean) and [`actual_neutral_Frohlich_operator_graph`](FrohlichActualNeutralHamiltonian.lean);
- [`actual_neutral_Frohlich_graph_rayleigh`](FrohlichActualNeutralSpectralLower.lean), [`actual_neutral_Frohlich_operator_energy_lower`](FrohlichActualNeutralSpectralLower.lean), and [`actual_neutral_Frohlich_real_spectrum_lower`](FrohlichActualNeutralSpectralLower.lean);
- the [full and normalized momentum form estimates](FrohlichActualUnconditionalNeutral.lean).

On physical form-domain states the inequality is

```
H ≥ (1/2) T − C(q)(α + α²) N
```

with the mass factor included for unnormalized vectors. The original form agrees with the corresponding operator Rayleigh value; every point of the actual Hamiltonian's real-resolvent spectrum lies above −C(q)(α + α²)N. The form Hilbert construction uses the true closed electron weak-derivative and phonon-number domain, with exact original complex polarization, all infinite Fock sectors, and injective dense embedding into the physical L² Hilbert space. The [ordinary mixed-state finite-spin kinetic Lieb–Thirring theorem](FrohlichActualOrdinarySpinLT.lean) is proved rather than assumed; its universal positive nonsharp constant KL is constructed from the even compact unit-mass kernel, literal Pauli occupation, and real-space central differences.

The previously verified canonical self-adjoint physical neutral Hamiltonian and stability inequality remain unchanged. The actual compact finite Fock core is now proved nonempty for positive spin multiplicity and finite nonempty electron labels, and the spectral bottom is identified with the compact-core Rayleigh infimum. The translated physical cluster product is constructed explicitly with simultaneous electronic spin-position antisymmetrization and phonon symmetrization; exact disjoint-support normalization, total mass, phonon number and electronic kinetic additivity are verified. Cross ordered Coulomb and remote position vertex and annihilation estimates hold at positive separation. Intracluster Coulomb and full field expectation identities, full energy subadditivity and the thermodynamic limit remain outside this verification. No sharp kinetic Lieb–Thirring constant is claimed.

Additional terminal declarations:

- [Nonzero physical vacuum and compact-core spectral bottom](FrohlichActualThermalRayleigh.lean).
- [Exact normalized cluster mass](FrohlichActualClusterIsometry.lean), [finite Fock mass and number](FrohlichActualClusterConvolution.lean), and [finite Fock kinetic factorization](FrohlichActualClusterFiniteKinetic.lean).
- [Separated cross interactions and remote annihilation bound](FrohlichActualClusterSeparation.lean).

## Replay

This closure deliberately reuses 426 exact shared project source modules in the [London physical Hamiltonian supplement](../../uniform-exact-london-law/lean-physical-london-law/README.md), included in the same repository. There are 717 proof modules in this source closure, comprising 291 local and 426 shared London sources; the earlier terminal audit source is not counted as a proof module. The [manifest](MANIFEST-FULL-PROOF.json) pins relative source paths, SHA-256 hashes, dependency order and 1269 distinct printed declarations using only standard Lean axioms. The 21-module, 39-report cluster supplement passed a fresh native replay on 27 December 2026; all 696 previous source and object fingerprints were checked before and after compilation, and every new compiled object and interface matched the corresponding development compilation byte-for-byte. See [cluster verification](VERIFICATION-PHYSICAL-CLUSTERS.json), [operator verification](VERIFICATION-PHYSICAL-HAMILTONIAN.json) and [prior LT verification](VERIFICATION-ORDINARY-SPIN-LT.json). The dependency count is not a count of new results; all 717 modules were not rebuilt simultaneously from scratch.

The principal theorem underwent independent mathematical and read-only native-evidence review before this package was prepared. The clean staging replay is not a second independent reviewer run. With the pinned Lean 4.24.0 toolchain, Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` and locked dependencies and cache already prepared (for example, using `lake exe cache get`):

```sh
python3 replay_full_proof.py --check
lake env python3 replay_full_proof.py
```

Run from this directory in the same repository checkout as the linked London supplement. The script builds in dependency order in a fresh temporary directory, verifying source hashes, toolchain, dependency revisions and axiom logs without relying on old project binaries. See [dependency notices](DEPENDENCY-NOTICES.md).
