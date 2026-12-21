# Finite-spin sewing and exact density repair

This [paper](../lieb-density-openness.pdf) supplement verifies the
repair construction in the original spin register. It proves the mass
split, absence of interference, simultaneous spin-position exchange,
and exact almost-everywhere density repair for a filler satisfying the
stated support, density, and integrability hypotheses.

It does not construct the Sobolev filler or prove joint continuity,
openness, or the fibration statement. The main declaration is
`LiebFiniteSpinSewing.exact_repair_density_ae`.

## Replay

Use the committed Lean 4.24.0 toolchain and Lake lockfile:

```sh
lake exe cache get
lake env lean -j 1 -M 1200 LiebFiniteSpinSewing.lean
```

The four included axiom audits use only `propext`,
`Classical.choice`, and `Quot.sound`. `SHA256SUMS` pins the
proof source and replay inputs.
