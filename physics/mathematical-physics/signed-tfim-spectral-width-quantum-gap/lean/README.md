# Lean supplement: a finite signed TFIM spectral-gap lower bound

`SignedTFIM.signedTFIM_sharp_quantum_lower_gap` proves the universal finite lower bound for the transverse-field Ising Hamiltonian on a nonempty finite spin set, for a symmetric real interaction matrix and arbitrary real longitudinal fields. If the interaction spectral width `w` is less than the smallest transverse field `η`, the ground eigenvalue is simple and every other eigenvalue lies at least `2√(η(η−w))` above it.

This supplement certifies the lower bound only. It does not certify saturation, the critical-width result, or the effective dipole corollary.

## Verify

From this directory in a clean checkout, with Lean 4.24.0, Lake, Python 3, and Git available, run:

```sh
bash verify.sh
```

The script checks the lock, obtains the official Mathlib cache, builds the Lean project, and runs `StatementAudit.lean`, which prints the statement and kernel axioms of `SignedTFIM.signedTFIM_sharp_quantum_lower_gap`.
