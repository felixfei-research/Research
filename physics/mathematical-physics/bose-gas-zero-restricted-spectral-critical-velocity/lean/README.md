# An occupied bounded momentum sector

This Lean supplement checks the bounded-sector extraction in §4 of the [paper](../bose-gas-zero-restricted-spectral-critical-velocity.pdf). The three spectral moment bounds give an occupied momentum label with a positive axial component, a bounded norm, and the stated low excitation ratio.

The microscopic trial construction, proof of the moment bounds, and thermodynamic limit are outside this supplement.

## Replay

Run the following from this directory with Elan and the checked-in Lake lock:

```sh
shasum -a 256 -c SHA256SUMS
lake exe cache get
lake env lean -j 1 OccupiedMomentumSector.lean
```

Lean v4.24.0; Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. The 2 explicit
`#print axioms` checks use only `propext`, `Classical.choice`, and
`Quot.sound`.
