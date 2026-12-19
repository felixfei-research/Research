# Lean: the convergent critical angular integrability test

This supplement formalizes the convergent direction of Theorem 2 of
[the manuscript](https://github.com/felixfei-research/Research/blob/338d528f166cc6bca91eb287eab470e293e80211/mathematics/probability/branching-brownian-angular-integrability/proof.md#the-convergent-critical-test).
For dimension `d ≥ 3`, finite angular measure, and the projected branching
Brownian motion inputs below, finiteness of the tail integral of
`L(y)^(-1/p*)` implies almost-sure finiteness of the angular integral
of `Z∞^p* / L(log(e + Z∞))`, where `p* = 1 + 1/(d-2)`.
The endpoint is `BBMConvergent.actual_bbm_critical_convergent`.

`ActualProjectedBBM` and its nested records make the analytic and
probabilistic inputs explicit: the binary killed genealogy and its independent
daughter laws and exact many-to-one/Campbell identities; the killed
Brownian Markov composition, fixed-wall reflection and harmonic-gap inputs;
the projected martingale limits and tightness, and the printed finite-time
no-crossing comparison; and the Graham–Mytnik–Ryzhik radial crossing theorem
in the convergent case. The continuous positive extension of `L`, eventual
monotonicity, and the Potter inequalities are supplied, as are the wall
asymptotics `g(s)/log(s) → a` and `g(n)/sqrt(1+n) → 0`.
The proof derives the three-block endpoint bound, the tree fractional moment
and its limiting bound, the Potter Laplace mixture and exact logarithmic
substitution, and the joint angular integral by Tonelli. It uses the radial
test to obtain the no-crossing exhaustion, derives equality of the two limits
on each no-crossing event using tightness and uniqueness in measure, and then
uses countable Fubini. Neither angular integrability nor equality of the limits
is an input. The underlying BBM and the cited Brownian and radial results are
not constructed in Lean. The divergent direction is a separate supplement.

## Reproduction

Use the Lean toolchain and Mathlib commit listed in this directory, with a
compiled Mathlib checkout. Set `MATHLIB_ROOT` to that checkout. If the compiled
dependency packages are stored separately, set `LEAN_PACKAGES_DIR` to their
parent directory. Run `./verify`; it builds in a separate temporary directory
and prints the endpoint signatures and axiom dependencies.
