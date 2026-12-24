# Lean: actual planar Santaló and reduction identities

This source-closed supplement covers the actual convex-body reduction identities (2.1)–(2.2) and the planar geometry used in Section 3, including the classical centered planar Blaschke–Santaló theorem without smoothness assumptions. The actual disk area and positive quadratic ellipse area are verified. Two actual area lower bounds of π then force a determinant-one ellipse and literal symplectic self-polarity. The contact-plane reconstruction is verified with the precise hypotheses in its statement.

Twenty-eight source modules (27 proof modules and one definition-only statement provider) and one combined audit driver were checked with Lean 4.24.0 and Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. Four previously verified reduction modules were replayed, not counted as new work. The combined driver checks 40 named declarations using only the standard Lean axioms.

Key endpoints: `EHZQuarterTurn.actualConvexBody_lagrangian_reduction_polarity_and_reconstruction`, `EHZQuarterTurn.ordinary_planar_santalo_actual_nonsmooth`, and `EHZQuarterTurn.actualPlanarSaturation_is_normalized_ellipse`.

The ordinary planar Santaló theorem is an existing cited result. This supplement does not prove EHZ capacity recognition, reduction monotonicity, the instantiation of all higher-dimensional geometric reduction hypotheses, or the entire capacity-product equality theorem. The [normalized contact-to-ellipsoid supplement](../lean/) treats the later conditional rigidity step.

[Build order](BUILD-ORDER.md) · [Native verification](native-audit.json) · [SHA-256 pins](SHA256SUMS)
