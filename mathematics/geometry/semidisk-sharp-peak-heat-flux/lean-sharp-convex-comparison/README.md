# The sharp semidisk comparison and equality rigidity

This supplement checks the comparison and rigidity in the
[original proof](https://github.com/felixfei-research/Research/blob/0308af0aa4829e14cf79c07c4522e9d3878f53e0/mathematics/geometry/semidisk-sharp-peak-heat-flux/proof.md)
(blob `fb0cb46835a84c8ef30d4374d94985a8b66b708d`), conditional on its explicit
convex-domain analytic readouts. It does not itself construct the physical
Dirichlet eigenfunction or its Sobolev boundary trace on arbitrary nonsmooth
convex domains.

`SemidiskModel.universal_sharp_semidisk_comparison_and_rigidity` proves
that the normalized boundary flux is bounded almost everywhere by
`1/(√π·j·|J₀(j)|)`. If this value is the essential supremum (expressed as
the least almost-everywhere upper bound), the positivity set of the normalized
zero-extended eigenfunction is a translated and rotated semidisk of radius
`j/k`. The theorem derives shape rigidity from compactness of the
boundary-point and unit-normal parameters and equality of the actual
normalized Cartesian overlap. There is no assumed extremizing sequence or
supremum-attaining boundary point, and no assertion at the corners.

The separate `same_first_root_model_attains_sharp` proves attainment by
the actual, normalized semidisk first Rayleigh mode at the same first Bessel
zero. Its diameter flux has the stated essential supremum with respect to
length, not merely the right value at a single point. The public first-mode
package supplies the bound on the arc and the previously checked midpoint
positive-length neighborhoods.

## Inputs and derived steps

The comparison takes the bounded-domain zero-extended eigenfunction
continuous and normalized, with its physical boundary flux and good
supporting-line charts almost everywhere. The chart input exposes the tested
Green identity, the local graph with its differentiability and flux
Lebesgue-point readouts, the Cartesian-to-polar derivative and energy
readouts, regularity/integrability of compact weak-test products, and
local-uniform subsequence compactness of the rescalings (Arzelà–Ascoli).
It also takes the independent Weyl regularity theorem for continuous weak
harmonic functions in its real-analytic form. Deriving these inputs from the
convex PDE and Sobolev trace construction is outside this supplement.

The boundary tangent measure limit is proved from graph differentiability
and the flux Lebesgue point, not supplied as a flat slope. The proof
computes the distributional half-plane source, identifies subsequential
blow-up limits by analytic uniqueness, and derives uniform angular
convergence. It derives the polar angular inequality by testing the Green
identity and integrating weak angular derivatives. The Wronskian estimate
then comes from actual nonnegative trapezoid tests, a proved near-origin
bound, and one-dimensional Lebesgue differentiation. The final overlap
uses the Bessel norm identity and true Lebesgue-preserving rigid motions.
The weak angular comparison, nonnegative Wronskian, optimal constant, and
equality shape are not inputs.

## Replay

Use official Lean 4.24.0, Git hash `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`,
and a trusted prepared dependency cache at the exact tracked revisions in
`lake-manifest.json`. The Mathlib pin is
`f897ebcf72cd16f89ab4577d0c826cd14afaafc7`.

    bash verify.sh /path/to/.lake/packages /path/to/exact-public-Research-checkout

The checkout argument is optional; otherwise the runner retrieves only the
hashed Lean sources from the stated immutable public commit. When given the
checkout, the runner is offline. It builds the exact public prior files and
local modules into fresh disposable scratch. It neither rewrites the checkout
nor the prepared cache and does not build or download Mathlib.
