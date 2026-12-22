# EHZ contact-to-quadratic-gauge rigidity in Lean 4

This package verifies the contact-to-quadratic part of Sections 4–5 of the [paper](../symplectic-polar-ehz-capacity-equality.pdf).

The input is a finite-dimensional complex inner-product space with its canonical real inner product and quarter turn $Jx=ix$. A continuous gauge $g$ is nonnegative, definite, absolutely homogeneous and subadditive. Its unit body is assumed symplectically self-polar, and its normalized contact planes satisfy $g(ax+by)^2=a^2+b^2$ for $g(x)=g(y)=1$ and $\langle Jx,y\rangle_{\mathbb R}=1$.

The proof derives the Minty quarter-turn law from the attained support graph and obtains a positive symmetric real-linear $S$ with $g(u)^2=\langle Su,u\rangle_{\mathbb R}$ and $SJS=J$. The capacity argument supplying the contact planes, the positive square-root step, and the full equality classification are not formalized here.

## Sources in build order

1. [Analytic Minty rigidity](EHZQuarterTurnRigidity.lean) ([original verification](verification.json))
2. [Minty objective and graph prerequisites](EHZMintyPrerequisites.lean)
3. [Subgradient rotation on contact planes](EHZContactPlaneSubgradientRotation.lean)
4. [Attainment and uniqueness of the Minty selection](EHZAttainedMintySelection.lean)
5. [Recovering the gauge from the inverse linear selection](EHZOriginalGaugeOfLinearMinty.lean)
6. [Contact-to-quadratic gauge rigidity](EHZContactGaugeRigidity.lean)

[Verification and exact source hashes](contact-to-quadratic-verification.json)

For replay, use Lean **4.24.0** and a built [Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7). Put fresh copies of the six sources in one directory on the Lean search path, compile the first five in order to temporary modules, then check the sixth without writing an output object. Its four named audits report only `propext`, `Classical.choice`, and `Quot.sound`.
