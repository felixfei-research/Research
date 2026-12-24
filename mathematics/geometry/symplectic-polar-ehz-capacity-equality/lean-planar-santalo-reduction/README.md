# Lean: full capacity-product equality manuscript

The kernel-verified endpoint `EHZQuarterTurn.actualEHZ_capacity_product_main_manuscript` includes the actual capacity-product bound, the unnormalized equality classification in both directions, and the self-polar capacity-π characterization. It is a complete formalization of the paper's mathematical deduction relative to precisely six **explicit standard/cited EHZ capacity facts** (`ActualEHZCitedFacts`): positivity on centered convex bodies, quadratic homogeneity, linear symplectic invariance, unit ball normalization, planar capacity=area, and nondecrease under centrally symmetric Lagrangian reductions. The actual EHZ capacity construction and proofs of these capacity-theory facts remain external; the endpoint does not assume the target bound, equality, self-polarity, contact planes, or rigidity.

The actual reduction identities (2.1)–(2.2), classical symmetric planar Blaschke–Santaló and its equality case without smoothness, literal disk and ellipse areas, actual high-dimensional coordinates and compact convex reductions, normalized self-polarity and contact-plane (3.1), the nonsmooth [contact-to-ellipsoid rigidity](../lean/), positive scalar normalization, and the converse are connected in one source-closed graph. The classical planar Santaló theorem and previously known product bound are not new scientific results.

The complete replay has 44 source modules (43 proof modules and one statement/definition provider), including 36 prior exact providers and eight new proof modules. The actual combined audit checks 88 named declarations using only `propext`, `Classical.choice`, and `Quot.sound`; 26 checks belong to the eight added sources. The six capacity inputs are theorem hypotheses, not added kernel axioms.

[Full build order](BUILD-FULL-CAPACITY-MANUSCRIPT.md) · [Full native verification](native-audit-full-manuscript.json) · [Full SHA-256 source pins](SHA256SUMS-FULL-CAPACITY-MANUSCRIPT)

Earlier scoped planar package: [build order](BUILD-ORDER.md) · [native verification](native-audit.json) · [SHA-256 pins](SHA256SUMS)
