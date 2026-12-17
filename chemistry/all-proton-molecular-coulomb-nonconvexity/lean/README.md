# Lean check of the six-site arithmetic

This supplement checks the finite arithmetic in the paper's six-site certificate. It does not formalize the continuum Coulomb Hamiltonian, reduction to the six-site energy, electronic binding, or molecular nonconvexity theorem.

- `all_six_site_pair_brackets` checks the integer-square brackets for the 15 pairs of the six scaled sites.
- `every_triple_mask_lower` checks the lower bound `-36131` for every three-site mask, and `pair_and_quad_witnesses` and `witness_cardinalities` check the pair and quadruple upper witnesses `-36187` and `-36446`. The energies here are in units of 1/10000.
- `midpoint_gap_of_certified_enclosures` propagates the stated per-site error of 11/1000000 to a midpoint defect lower bound of 36968/1000000, conditional on the displayed energy enclosures.

Run from this directory with [Elan](https://github.com/leanprover/elan):

```sh
lean AllProtonDiscrete.lean
```

The toolchain is pinned to Lean 4.24.0; only the shipped standard library is used. The source prints the axioms of each exported claim. The replay uses kernel-checked proofs, not native decision procedures.
