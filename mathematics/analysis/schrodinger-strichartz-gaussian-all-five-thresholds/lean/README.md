# Gaussian Strichartz quartics in dimensions 2, 3, and 4

These Lean files check the sign-determining optimizations in §4 of the [paper](../schrodinger-strichartz-gaussian-all-five-thresholds.pdf): all complex null polarizations and the two endpoints in dimension 2, and the radial optimizations in dimensions 3 and 4.

The full normal-space reduction, uniform Taylor estimates, and modulation on the Gaussian orbit are outside these files, as are the dimension-1 argument and the prior dimension-5 result.

## Replay

Run the following from this directory with Elan and the checked-in Lake lock:

```sh
shasum -a 256 -c SHA256SUMS
lake exe cache get
lake env lean -j 1 StrichartzDim2AllPolarizations.lean
lake env lean -j 1 StrichartzDim3Quartic.lean
lake env lean -j 1 StrichartzDim4Quartic.lean
```

Lean v4.24.0; Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. The 7 explicit
`#print axioms` checks use only `propext`, `Classical.choice`, and
`Quot.sound`.
