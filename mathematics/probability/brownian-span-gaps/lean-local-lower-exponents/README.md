# Lean: local lower exponents for Brownian span gaps

This supplement formalizes the deterministic local lower-bound conclusion
of [Part II, Section 4](https://github.com/felixfei-research/Research/blob/55da89e31dd497fb82641f5b8f4e3bb63e7c59c6/mathematics/probability/brownian-span-gaps/proof.md#4-what-the-level-measure-forces).
On an open lag interval containing the supplied affine copy, the Hausdorff
dimension of the actual relative span boundary is at least 1/2. For every
real exponent below 1/2, the logarithmic component-count ratios for both
phases are eventually at least that exponent as the positive length cutoff
decreases to zero. The counted components are global components of the
original relative phases whose closures are contained in the open interval.
The endpoint is `BrownianSpan.printed_lower_count_eventual`.

The inputs are the local affine chart of the manuscript (membership
equivalent to nonnegative sign), the Hölder property of the local function
in its continuous extended form, and the positive finite level measure
with finite energies and the two original quantitative dyadic sign
oscillations in all sufficiently late proportional blocks. These are the
prior local-copy/level results of Sections 2–3, not lower dimension or
count hypotheses. The proof selects an actual positive-mass restriction,
derives the Hausdorff comparison from the energy potential, constructs
a genuine phase interval around each serving point, and bounds the mass of
the points served by the same global component. It derives the exact
at-most-two loss at the endpoints of the interval, interpolates to every
small length cutoff, and identifies the counted subtype with the printed
relative components.

The supplement does not construct the Brownian local copy or the level
measure, establish the almost-sure localization of Section 5 for all
intervals, or prove Part I, the global upper bounds, or a ranked-length
law. The separately published upper supplement provides the unchanged
relative span/phase definitions and existing component geometry.

## Reproduction

Use the listed Lean toolchain and exact Mathlib checkout with prepared
compiled dependencies. Set `MATHLIB_ROOT` and optionally
`LEAN_PACKAGES_DIR`. Run `./verify` alongside the unchanged
`lean-global-upper-exponents/` sibling, or set
`SPAN_UPPER_REFERENCE_DIR` to its source directory at the linked public
revision. Exact transitive provider Git blobs are checked and compiled
with the new sources in a disposable directory.
