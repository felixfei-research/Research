# Lean supplement: full signed TFIM gap and collective full-matrix limits

`SignedTFIM.signedTFIM_sharp_quantum_lower_gap` proves the universal finite lower bound for the transverse-field Ising Hamiltonian on a nonempty finite spin set, for a symmetric real interaction matrix and arbitrary real longitudinal fields. If the interaction spectral width `w` is less than the smallest transverse field `η`, the ground eigenvalue is simple and every other eigenvalue lies at least `2√(η(η−w))` above it.

The same Lean directory also contains the [collective full-matrix gap limits](COLLECTIVE-LIMITS.md). For each fixed transverse field `η > 0` and interaction width `0 ≤ w < η`, `SignedTFIM.collectiveFullGap_subcritical_limit` proves convergence of the gap in the uniform rank-one sequence to `2√(η(η−w))`. At `w = η`, `SignedTFIM.collectiveFullGap_critical_limit` proves convergence to zero. These statements concern the full matrix, not just the permutation-symmetric subspace. Together with the finite lower bound, they verify the principal sharp-gap theorem, including asymptotic optimality and critical width. The separate [effective dipole supplement](../lean-effective-dipole/README.md) has its own scope.

## Verify

From this directory in a clean checkout, with Lean 4.24.0, Lake, Python 3, and Git available, run:

```sh
bash verify.sh
```

The script checks the lock, obtains the official Mathlib cache, builds the Lean project, and runs `StatementAudit.lean`, which prints the statement and kernel axioms of `SignedTFIM.signedTFIM_sharp_quantum_lower_gap`.

To verify the collective limit statements, follow the separate replay in [COLLECTIVE-LIMITS.md](COLLECTIVE-LIMITS.md). It audits both limit declarations.
