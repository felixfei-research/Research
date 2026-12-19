# Brownian span: global upper exponents

Lean formalization of the global upper estimates in [Part II §1 of the manuscript](https://github.com/felixfei-research/Research/blob/6dbb9393e2b02c6678c1f2efd236044c64ff55db/mathematics/probability/brownian-span-gaps/proof.md#1-global-upper-bounds).

The span is the set of lags with an actual zero path increment, in the relative lag interval [0,1]. For almost every path and every δ>0, sufficiently fine dyadic meshes admit a cover of the relative boundary whose normalized log count is at most 1/2+δ. The same bound holds simultaneously for both signs and all windows, for actual connected components longer than the mesh whose relative closures lie in a window. Zero counts are represented by max(1,count). The dyadic formulation is the usual upper-exponent formulation (monotonicity in the mesh transfers it to intermediate scales).

The proof uses the triangular starting-time geometry and actual attained extrema, the normal endpoint shift, a finite first-moment bound, and two applications of Borel–Cantelli. Opposite sign blocks give actual slopes of both signs for every sufficiently small lag by a telescoping sum. Component endpoints are derived as the infimum and supremum of the actual connected component; the finite count is obtained by injection into dyadic cells with at most one extra component incident to zero.

Classical Brownian inputs are explicit: the independent bridge plus standard normal endpoint representation, measurable fixed-lag extrema of the bridge, the sub-half-Hölder path modulus in an equivalent dyadic form, and the independent sign-block events with probability 1/4 from independent increments and the reflection principle. These inputs are not constructed in Lean. Neither lower exponents, nonemptiness or Cantor classification, ranked lengths, nor the entire manuscript are claimed here.

## Reproduce

Use Lean 4.24.0 and a built Mathlib checkout at the commit recorded in `mathlib-revision`. Set `MATHLIB_ROOT` and run `./verify`. An existing alternate package cache can be selected with `LEAN_PACKAGES_DIR`; the default is the pinned checkout's own `.lake/packages`. The runner builds its modules in a temporary directory and checks the exact theorem statements and their axiom dependencies.
