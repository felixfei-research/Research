# Neutral Fröhlich stability and separated physical Fock cluster interaction estimates

This source supplement verifies the first inequality of Theorem 1 of the [paper](../fermionic-frohlich-critical-neutral-stability.pdf) for arbitrary finite N ≥ 1 at exactly U = 2α, α > 0 and positive integer spin multiplicity q. The canonical physical self-adjoint Hamiltonian on the full infinite Fock space is constructed explicitly. Main terminal declarations:

- [`actual_neutral_Frohlich_selfadjoint`](FrohlichActualNeutralHamiltonian.lean) and [`actual_neutral_Frohlich_operator_graph`](FrohlichActualNeutralHamiltonian.lean);
- [`actual_neutral_Frohlich_graph_rayleigh`](FrohlichActualNeutralSpectralLower.lean), [`actual_neutral_Frohlich_operator_energy_lower`](FrohlichActualNeutralSpectralLower.lean), and [`actual_neutral_Frohlich_real_spectrum_lower`](FrohlichActualNeutralSpectralLower.lean);
- the [full and normalized momentum form estimates](FrohlichActualUnconditionalNeutral.lean).

On physical form-domain states the inequality is

```
H ≥ (1/2) T − C(q)(α + α²) N
```

with the mass factor included for unnormalized vectors. The original form agrees with the corresponding operator Rayleigh value; every point of the actual Hamiltonian's real-resolvent spectrum lies above −C(q)(α + α²)N. The form Hilbert construction uses the true closed electron weak-derivative and phonon-number domain, with exact original complex polarization, all infinite Fock sectors, and injective dense embedding into the physical L² Hilbert space. The [ordinary mixed-state finite-spin kinetic Lieb–Thirring theorem](FrohlichActualOrdinarySpinLT.lean) is proved rather than assumed; its universal positive nonsharp constant KL is constructed from the even compact unit-mass kernel, literal Pauli occupation, and real-space central differences.

The previously verified self-adjoint physical neutral Hamiltonian, stability inequality and compact-core spectral variational identity remain unchanged. The translated physical cluster product retains exact mass, phonon number and electronic kinetic factorization. The full finite compact cluster trial now has an exact intracluster ordered Coulomb repulsion decomposition and a cross repulsion upper bound of order inverse separation. For a fixed adjacent left or right phonon-sector pair with the other cluster as spectator, the original integrated physical field expectation has the exact annihilation coefficient, exact intra-cluster field times spectator mass and a remote error bounded by inverse squared separation with translation-independent integrals. The full finite occupation sum of field terms, energy subadditivity and the thermodynamic limit remain outside this verification. No sharp kinetic Lieb–Thirring constant or UV-cutoff convergence is claimed.

Additional terminal declarations:

- [Nonzero physical vacuum and compact-core spectral bottom](FrohlichActualThermalRayleigh.lean).
- [Exact normalized cluster mass](FrohlichActualClusterIsometry.lean), [finite Fock mass and number](FrohlichActualClusterConvolution.lean), and [finite Fock kinetic factorization](FrohlichActualClusterFiniteKinetic.lean).
- [Actual intracluster repulsion identity and finite trial bound](FrohlichActualClusterFiniteRepulsion.lean).
- [Actual adjacent-sector field, exact intra expectation and uniform remote decay](FrohlichActualClusterAdjacentFieldDecay.lean).

## Replay

This closure deliberately reuses 426 exact shared project source modules in the [London physical Hamiltonian supplement](../../uniform-exact-london-law/lean-physical-london-law/README.md), included in the same repository. There are 738 proof modules in this source closure, comprising 312 local and 426 shared London sources; the earlier terminal audit source is not counted as a proof module. The [manifest](MANIFEST-FULL-PROOF.json) pins relative source paths, SHA-256 hashes, dependency order and 1310 distinct printed declarations using only standard Lean axioms. The 21-module, 41-report cluster interaction supplement passed a fresh native replay on 27 December 2026; all 717 previous source and object fingerprints were checked before and after compilation, and every new compiled object and interface matched the corresponding development compilation byte-for-byte. See [interaction verification](VERIFICATION-PHYSICAL-CLUSTER-INTERACTIONS.json), [cluster verification](VERIFICATION-PHYSICAL-CLUSTERS.json), [operator verification](VERIFICATION-PHYSICAL-HAMILTONIAN.json) and [prior LT verification](VERIFICATION-ORDINARY-SPIN-LT.json). The dependency count is not a count of new results; all 738 modules were not rebuilt simultaneously from scratch.

The principal theorem underwent independent mathematical and read-only native-evidence review before this package was prepared. The clean staging replay is not a second independent reviewer run. With the pinned Lean 4.24.0 toolchain, Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` and locked dependencies and cache already prepared (for example, using `lake exe cache get`):

```sh
python3 replay_full_proof.py --check
lake env python3 replay_full_proof.py
```

Run from this directory in the same repository checkout as the linked London supplement. The script builds in dependency order in a fresh temporary directory, verifying source hashes, toolchain, dependency revisions and axiom logs without relying on old project binaries. See [dependency notices](DEPENDENCY-NOTICES.md).
