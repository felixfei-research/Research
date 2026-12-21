# Finite zero-field signed-generator intertwining

This Lean supplement checks the generator identity in §2 of the [paper](../rubinstein-duke-zero-field-renewal-gap.pdf) for the open, finite zero-field chain. Lifting weights on occupied marked labels by the Walsh signs intertwines the signed generator with the killed marked generator.

It does not show that the Walsh sectors exhaust the relevant spectrum, establish dominance of the one-mark sector, or prove the cubic spectral-gap asymptotic.

## Replay

Run from this directory with Elan and the checked-in Lake lock:

```sh
shasum -a 256 -c SHA256SUMS
lake exe cache get
lake env lean -j 1 SignedKilledSector.lean
```

Lean v4.24.0; Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. The explicit audit is
`RubinsteinDuke.zero_field_signed_generator_intertwines_killed_sector`.
