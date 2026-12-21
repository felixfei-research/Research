# Position-only rim flux and Gauss-map obstruction

This Lean supplement checks the position-only boundary flux in §4 and the signed Gauss-image obstruction in §5 of the [paper](../conical-thin-sheets-position-only.pdf). The flux needs no normal derivative estimate; the curvature lower bound uses the stated Gauss-map area estimate.

The smoothing, center estimate, area formula, and full logarithmic energy bound are outside this supplement.

## Replay

Run the following from this directory with Elan and the checked-in Lake lock:

```sh
shasum -a 256 -c SHA256SUMS
lake exe cache get
lake env lean -j 1 BKNPositionOnly.lean
```

Lean v4.24.0; Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. The 2 explicit
`#print axioms` checks use only `propext`, `Classical.choice`, and
`Quot.sound`.
