# Physical Strong Scott comparison from Ivrii estimates and Thomas–Fermi minimization

This source-only supplement extends [the Ivrii and Thomas–Fermi energy comparison](../lean-ivrii-raw-tf-comparison/README.md) for the [paper](../pointwise-strong-scott-coulomb-core.pdf). Prior packages and manuscript are unchanged.

This supplement derives the chemical-potential bound from the actual Thomas–Fermi Euler relation and finite comparable mass, using the translated three-dimensional cutoff Coulomb kernel with exponent 3/2. An explicit uniform-ball diffuse trial of the prescribed mass has kinetic energy of order radius to the power minus two and Hartree energy of order radius to the power minus one. The fixed-mass variational minimizing property therefore implies nonpositive Thomas–Fermi energy. The final theorem actual_ground_scott_from_ivrii_tf_minimizer gives the physical growing-core relative density bound and strict positivity whenever its explicit relative error is below one. No normalized raw B4 comparison, Thomas–Fermi kinetic, screening, chemical-potential or nonpositive-energy estimate is assumed. External inputs remain the exact cited Ivrii inner and outer physical comparisons and their applicability, a nonnegative measurable integrable L5/3 Thomas–Fermi density of comparable mass satisfying the actual fixed-mass minimizing property and Euler relation, the actual hydrogen spectral eigenfamily with pointwise HasSum, classical two-sided profile and tail, and the actual ground eigenvector/Rayleigh minimum. The cited literature proofs, Thomas–Fermi existence and Euler derivation, hydrogen spectral family and classical profile construction remain external. This is not an unconditional full literature theorem or an interstitial density-positivity result. The chemical bound depends on the number of centers and comparable mass fraction.

## Replay

251 modules: 8 new and 243 byte-identical shared sources. 583 distinct explicit declaration audits, 25 new. Use Python 3, Git, Lean 4.24.0 and pinned Mathlib revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7:

```sh
lake exe cache get
python3 replay.py
```

The runner checks exact source order, fingerprints, package revisions and 137 toolchain modules. It constructs fresh project objects in an isolated temporary workspace and rebuilds sixteen pinned dependency sources, plus missing cache objects if needed. Default per-process memory limit: 6144 MB.

[SHA256SUMS](SHA256SUMS) pins inputs; [audited-declarations.tsv](audited-declarations.tsv) records all 583 audits with only the standard Lean axioms. [verification.json](verification.json) records scope and replay counts.
