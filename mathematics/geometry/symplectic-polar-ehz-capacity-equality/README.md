[Research](../../../README.md) / [Geometry](../README.md) · [All papers](../../../catalog/index.md)

# Equality in the Ekeland–Hofer–Zehnder capacity product inequality for symplectic polar pairs

Equality in the Berezovik–Karasev capacity-product bound characterizes positive dilations of linear symplectic images of the Euclidean unit ball among origin-symmetric convex bodies. The classification requires no boundary regularity.

For symplectically self-polar bodies, equality forces the dilation factor to be one. This answers [Berezovik’s 2025 uniqueness question, Remark 4.8](https://doi.org/10.1007/s40316-025-00251-0) for maximizers of Ekeland–Hofer–Zehnder capacity.

[**Paper**](symplectic-polar-ehz-capacity-equality.pdf) · [alphaXiv v4](https://www.alphaxiv.org/abs/2612.symplectic-polar-capacity-equalityv4.pdf) · [LaTeX](symplectic-polar-ehz-capacity-equality.tex) · [Citation](citation.bib)

Lean: [the full manuscript proof](lean-planar-santalo-reduction/) is kernel-verified relative to the six explicit standard/cited EHZ capacity properties. It includes both directions of the unnormalized equality classification, the capacity-product upper bound, and the self-polar capacity-π consequence. The EHZ capacity construction and proofs of those cited capacity properties remain external. [Contact-to-ellipsoid sources](lean/).

<!-- proof packages -->

## Lean

The capacity-product theorem uses six explicit facts about EHZ capacity. The planar inequality and the equality argument are included.

- [EHZ normalized contact-to-ellipsoid rigidity in Lean 4](lean/README.md)
- [Full capacity-product equality manuscript](lean-planar-santalo-reduction/README.md)

<!-- /proof packages -->
