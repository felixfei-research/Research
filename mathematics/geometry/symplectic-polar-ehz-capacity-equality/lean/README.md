# EHZ normalized contact-to-ellipsoid rigidity in Lean 4

This package verifies the geometric rigidity implication from the normalized contact hypotheses of the [paper](../symplectic-polar-ehz-capacity-equality.pdf) to its linear symplectic ellipsoid conclusion.

The input is a finite-dimensional complex inner-product space with its canonical real inner product and quarter turn $Jx=ix$. A continuous gauge $g$ is nonnegative, definite, absolutely homogeneous and subadditive. Its unit body is assumed symplectically self-polar. Its normalized contact planes satisfy $g(ax+by)^2=a^2+b^2$ for $g(x)=g(y)=1$ and $\langle Jx,y\rangle_{\mathbb R}=1$.

The proof obtains a positive symmetric real-linear $S$ with $g(u)^2=\langle Su,u\rangle_{\mathbb R}$ and $SJS=J$, then constructs a positive symmetric square root $T$ with $TJT=J$. The final Lean theorem proves that the literal gauge unit body is the image of the closed Euclidean unit ball under a linear symplectic equivalence. The [full manuscript supplement](../lean-planar-santalo-reduction/) now derives these input hypotheses from capacity-product equality relative to the six explicit cited capacity properties, and connects this package to the full equality classification. The capacity theory itself remains external.

## Sources in build order

1. [Analytic Minty rigidity](EHZQuarterTurnRigidity.lean) ([verification](verification.json))
2. [Minty objective and graph prerequisites](EHZMintyPrerequisites.lean)
3. [Subgradient rotation on contact planes](EHZContactPlaneSubgradientRotation.lean)
4. [Attainment and uniqueness of the Minty selection](EHZAttainedMintySelection.lean)
5. [Recovering the gauge from the inverse linear selection](EHZOriginalGaugeOfLinearMinty.lean)
6. [Contact-to-quadratic gauge rigidity](EHZContactGaugeRigidity.lean) ([verification](contact-to-quadratic-verification.json))
7. [Positive symplectic square root](EHZPositiveSymplecticSquareRoot.lean)
8. [Normalized body as a symplectic ellipsoid](EHZNormalizedBodySymplecticEllipsoid.lean)

[Verification and exact source hashes](spectral-and-normalized-ellipsoid-verification.json)

For replay, use Lean **4.24.0** and a built [Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7). Put fresh copies of these sources on a temporary Lean search path, compile the first seven in order, then check the eighth without writing an output object. The square-root file can also be checked on its own. The two standalone spectral audits and the final joined audit report only `propext`, `Classical.choice`, and `Quot.sound`.
