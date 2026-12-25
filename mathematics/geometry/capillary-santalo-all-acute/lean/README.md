# The signed horizontal comparison and actual fibre bound

Lean verification of the corresponding proof steps in [the audited manuscript](https://github.com/felixfei-research/Research/blob/165a361ad13f4140f1fa6574ac3b16256b5e234b/mathematics/geometry/capillary-santalo-all-acute/manuscript.tex).

Verifies the actual acute lens function and both partial derivatives, its signed tangent inequality and exact equality condition, the capillary gauge identity and roof bound, and the actual Lebesgue volume bound for the arbitrary preimage fibre. The signed comparison does not assume componentwise signs or an interval-shaped fibre.

The physical gradient identification and polar membership equivalence, convex capillary geometry, volume measurability and Fubini, horizontal centering, and functional Santaló inequality and final equality classification remain external. This is not an end-to-end capillary volume product proof.

Replay using Lean 4.24.0 and Mathlib at revision `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`:

```sh
lake env lean -o CapillarySignedTangent.olean CapillarySignedTangent.lean
lake env lean -o CapillarySignedFiber.olean CapillarySignedFiber.lean
```

[Verified statements and exact source hashes](native-audit.json).
