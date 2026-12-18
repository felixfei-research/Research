# Lean certificate: the vertical conveyor in tagged exclusion

Companion to “Geometry and norms” and “True vertical permutation geometry” in Felix Dongting Fei, *Diffusive invariance principle for the ordinary tagged particle in two-dimensional finite-range asymmetric exclusion* (17 December 2026, version 2).

The certificate defines the two-dimensional squeeze as an equivalence and the north jump on the punctured lattice with its explicit inverse. After conjugation by the squeeze, the north jump equals vertical translation composed with the two-half-row conveyor. The formal proof gives both row remappings and the corner connector. For any finite cloud, every vertical translation that hits the conveyor belongs to a union of two images of the cloud, of cardinality at most twice its size. This covers the discrete geometry, not Fourier estimates or the invariance principle.

With Elan, run from this directory:

```sh
lake exe cache get
lake build AxisTaggedConveyor
lake env lean Verify.lean
```
