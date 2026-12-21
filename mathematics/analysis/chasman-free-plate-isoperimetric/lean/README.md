# Radial density comparison for the free plate

This [paper](../chasman-free-plate-isoperimetric.pdf) supplement verifies
the strict interior and exterior ordering of the combined radial
energy-minus-mass density under the analytic hypotheses of Sections 4–6.
It also checks the equal-volume integration step and the conditional
Rayleigh-quotient consequence.

It does not establish the physical variational hypotheses, identify
the degree-one eigenmode, or prove the full isoperimetric theorem.
See `ChasmanFreePlate.equal_volume_density_comparison` and
`ChasmanFreePlate.rayleigh_output_of_density`.

## Replay

Use the committed Lean 4.24.0 toolchain and Lake lockfile:

```sh
lake exe cache get
lake env lean -j 1 -M 1200 ChasmanDensity.lean
```

The six included axiom audits use only `propext`,
`Classical.choice`, and `Quot.sound`. `SHA256SUMS` pins the
proof source and replay inputs.
