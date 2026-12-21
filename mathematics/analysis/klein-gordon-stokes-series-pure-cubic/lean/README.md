# All-index Stokes sign for the pure cubic

This Lean supplement checks the all-index convolution estimate and the real Abel-limit argument in §6 of the [paper](../klein-gordon-stokes-series-pure-cubic.pdf).

Given the stated scalar Wiener recurrence, the analytic boundary value, and the oriented jump relation, it verifies the positive-imaginary sign of the pure-cubic Stokes constant. It does not establish the nonlinear Borel continuation, the analytic jump formula, or existence of the breathers.

## Replay

Run the following from this directory with Elan and the checked-in Lake lock:

```sh
shasum -a 256 -c SHA256SUMS
lake exe cache get
lake env lean -j 1 KleinGordonStokesSign.lean
```

Lean v4.24.0; Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. The 2 explicit
`#print axioms` checks use only `propext`, `Classical.choice`, and
`Quot.sound`.
