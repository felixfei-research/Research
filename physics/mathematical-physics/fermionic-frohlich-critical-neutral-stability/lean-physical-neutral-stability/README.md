# Fröhlich stability at and above neutrality and finite neutral thermodynamic limit

This source supplement verifies the neutral stability inequality and thermodynamic-limit clause of Theorem 1 of the [paper](../fermionic-frohlich-critical-neutral-stability.pdf) for arbitrary finite N ≥ 1, α > 0 and positive integer spin multiplicity q: stability for U ≥ 2α and the thermodynamic limit at U = 2α. The canonical physical self-adjoint Hamiltonian on the full infinite Fock space is constructed explicitly. Main terminal declarations:

- [`actual_neutral_Frohlich_selfadjoint`](FrohlichActualNeutralHamiltonian.lean) and [`actual_neutral_Frohlich_operator_graph`](FrohlichActualNeutralHamiltonian.lean);
- [`actual_neutral_Frohlich_graph_rayleigh`](FrohlichActualNeutralSpectralLower.lean), [`actual_neutral_Frohlich_operator_energy_lower`](FrohlichActualNeutralSpectralLower.lean), and [`actual_neutral_Frohlich_real_spectrum_lower`](FrohlichActualNeutralSpectralLower.lean);
- the [full and normalized momentum form estimates](FrohlichActualUnconditionalNeutral.lean).

On physical form-domain states the inequality is

```
H ≥ (1/2) T − C(q)(α + α²) N
```

with the mass factor included for unnormalized vectors. The original form agrees with the corresponding operator Rayleigh value; every point of the actual Hamiltonian's real-resolvent spectrum lies above −C(q)(α + α²)N. The form Hilbert construction uses the true closed electron weak-derivative and phonon-number domain, with exact original complex polarization, all infinite Fock sectors, and injective dense embedding into the physical L² Hilbert space. The [ordinary mixed-state finite-spin kinetic Lieb–Thirring theorem](FrohlichActualOrdinarySpinLT.lean) is proved rather than assumed; its universal positive nonsharp constant KL is constructed from the even compact unit-mass kernel, literal Pauli occupation, and real-space central differences.

The actual canonical self-adjoint infinite Fock Hamiltonian at exact neutrality retains the verified stability lower bound and compact-core spectral variational identity. The full finite occupation field sum is identified with the original physical field on the same compact cluster trial as its exact mass, number and kinetic identities and Coulomb repulsion bound. Both cross errors vanish as separation tends to infinity. Exact coordinate and spin relabeling preserves physical symmetry, kinetic jets and the original energy, so arbitrary finite disjoint label sets give the true ground-energy subadditivity for every positive electron count. For every fixed positive integer spin multiplicity and positive coupling, the actual real spectral infima divided by electron number converge to their finite infimum over positive counts. This establishes the neutral stability inequality and thermodynamic-limit clause of Theorem 1; the separate U≥2α stability extension is verified below, while UV-cutoff convergence remains outside this verification. The limit value is not asserted.

Additional terminal declarations:

- [Nonzero physical vacuum and compact-core spectral bottom](FrohlichActualThermalRayleigh.lean).
- [Exact normalized cluster mass](FrohlichActualClusterIsometry.lean), [finite Fock mass and number](FrohlichActualClusterConvolution.lean), and [finite Fock kinetic factorization](FrohlichActualClusterFiniteKinetic.lean).
- [Actual intracluster repulsion identity and finite trial bound](FrohlichActualClusterFiniteRepulsion.lean).
- [Actual adjacent-sector field and full finite field sum](FrohlichActualClusterFiniteField.lean).
- [Exact physical closed-core energy and spectral subadditivity](FrohlichActualClusterRayleigh.lean).
- [Electron relabeling preserving spectral infimum](FrohlichActualLabelEnergy.lean).
- [Actual physical spectral thermodynamic-limit theorem](FrohlichActualThermalMain.lean), with [elementary convergence proof](FrohlichActualThermalFekete.lean).

For positive α and positive integer spin multiplicity, the actual canonical self-adjoint physical Hamiltonian is constructed also for U≥2α on the same literal complete weak electron derivative and phonon number form domain. The actual ordered positive Coulomb repulsion is obtained from finite-core identities and continuous extension, and the unshifted energy has the literal physical coefficient U/2 for the ordered Coulomb sum. Positivity gives the same stability constant independent of U; the corresponding actual real spectrum is nonempty and its infimum equals the true normalized compact-core infimum. At U=2α the superneutral construction has exactly the previously verified neutral operator graph. The earlier neutral spectral subadditivity and finite thermodynamic limit remain verified at U=2α only. Neither a nonneutral thermodynamic limit nor UV-cutoff convergence is asserted.

Additional terminal declarations for the stability extension:

- [Closed actual ordered Coulomb repulsion](FrohlichActualClosedRepulsion.lean).
- [Actual superneutral form](FrohlichActualSuperneutralForm.lean) and [canonical self-adjoint operator](FrohlichActualSuperneutralHamiltonian.lean).
- [Physical spectral lower bound](FrohlichActualSuperneutralSpectralLower.lean), [spectral variational identity](FrohlichActualSuperneutralRayleigh.lean), and [nonempty spectrum and exact neutral graph consistency](FrohlichActualSuperneutralConsistency.lean).

## Replay

This closure deliberately reuses 426 exact shared project source modules in the [London physical Hamiltonian supplement](../../uniform-exact-london-law/lean-physical-london-law/README.md), included in the same repository. There are 761 proof modules in this source closure, comprising 335 local and 426 shared London sources; the earlier terminal audit source is not counted as a proof module. The [manifest](MANIFEST-FULL-PROOF.json) pins relative source paths, SHA-256 hashes, dependency order and 1365 distinct printed declarations using only standard Lean axioms. The 8-module, 22-report stability extension passed a fresh native replay on 27 December 2026; all 753 previous source and object fingerprints were checked before and after compilation, and every new compiled object and interface matched the corresponding development compilation byte-for-byte. See [stability extension verification](VERIFICATION-PHYSICAL-SUPERNEUTRAL.json), [thermodynamic-limit verification](VERIFICATION-PHYSICAL-THERMODYNAMIC-LIMIT.json), [interaction verification](VERIFICATION-PHYSICAL-CLUSTER-INTERACTIONS.json), [cluster verification](VERIFICATION-PHYSICAL-CLUSTERS.json), [operator verification](VERIFICATION-PHYSICAL-HAMILTONIAN.json) and [prior LT verification](VERIFICATION-ORDINARY-SPIN-LT.json). The dependency count is not a count of new results; all 761 modules were not rebuilt simultaneously from scratch.

The principal theorem underwent independent mathematical and read-only native-evidence review before this package was prepared. The clean staging replay is not a second independent reviewer run. With the pinned Lean 4.24.0 toolchain, Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` and locked dependencies and cache already prepared (for example, using `lake exe cache get`):

```sh
python3 replay_full_proof.py --check
lake env python3 replay_full_proof.py
```

Run from this directory in the same repository checkout as the linked London supplement. The script builds in dependency order in a fresh temporary directory, verifying source hashes, toolchain, dependency revisions and axiom logs without relying on old project binaries. See [dependency notices](DEPENDENCY-NOTICES.md).
