# Periodic exterior gauge and contact

These Lean files check three components of §2 of the [paper](../euclidean-hodge-reflection-sharp-norm.pdf): the all-frequency periodic coclosed projection in exterior Fourier coordinates, contact from an even mollifier, and weak locality on measurable slack sets.

The files make the Hilbert-coordinate pairing, the contact test inputs, and the two L² convergence inputs explicit where needed. They do not prove the full Euclidean sharp-norm theorem.

## Replay

Run the following from this directory with Elan and the checked-in Lake lock:

```sh
shasum -a 256 -c SHA256SUMS
lake exe cache get
lake env lean -j 1 HodgeContact.lean
lake env lean -j 1 HodgeContactLocality.lean
lake env lean -j 1 PeriodicExteriorGauge.lean
```

Lean v4.24.0; Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. The 11 explicit
`#print axioms` checks use only `propext`, `Classical.choice`, and
`Quot.sound`.
