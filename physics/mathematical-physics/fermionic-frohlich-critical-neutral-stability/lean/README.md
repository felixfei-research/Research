# Exact neutral-coupling cancellation for Fröhlich polarons

This [paper](../fermionic-frohlich-critical-neutral-stability.pdf)
supplement verifies the cancellation of the interelectron Coulomb term
in the shifted-field identity at neutral coupling, in Section 4. The
pairwise Riesz identity, short-field decomposition, and integrability
conditions are inputs.

It does not prove the domain and commutator bounds, the exclusion
estimate, or the stability theorem. The main declaration is
`NeutralFrohlich.exact_neutral_fiber`.

## Replay

Use the committed Lean 4.24.0 toolchain and Lake lockfile:

```sh
lake exe cache get
lake env lean -j 1 -M 1200 NeutralFrohlichCancellation.lean
```

The two included axiom audits use only `propext`,
`Classical.choice`, and `Quot.sound`. `SHA256SUMS` pins the
proof source and replay inputs.
