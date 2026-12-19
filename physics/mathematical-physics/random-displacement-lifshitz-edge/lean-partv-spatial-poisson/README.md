# Part V: the spatially marked unfolded energy limit

Theorem `LifshitzEnergy.actual_lifshitz_partV_spatial_poisson` verifies
the joint count Laplace transforms in Part V for disjoint bounded
positive energy intervals crossed with coordinate boxes in the unit
cube. Both marks are checked: the rescaled barycentre of the squared
true eigenfunction and the same rescaling of its chosen actual maximum.
The limiting intensity of a box is its energy length times its
Lebesgue volume, with no checkerboard-phase multiplier.

The proof derives the two-cut eigenspace budget in (21) and the
individual-mode estimate. It converts the actual normalized cutoff
overlap to an exterior mass bound for the uncut eigenfunction. It
then bounds the barycentre by direct integration and excludes distant
maxima using the stated unit-ball elliptic estimate and normalization.
The block product law, energy and spatial boundary strips, and an
actual ordered matching argument finish the all-spectrum count limit.

The inputs are the named physical calibrations and good-event IMS /
min–max inputs of the companion [energy proof](../lean-partv-energy-poisson/),
the physical centre mesh estimates at original cutoffs, and the
standard spectral-basis/IMS form inputs for the original normalized
eigenfunctions and cutoff test states. The measured wavefunctions,
local elliptic unit-ball estimate, shrinking geometric/error budgets
and measurable maximum choice are explicit. The proof does not assume
localization of the true state or convergence of the marked counts.
The usual interpretation by a point-process convergence criterion is
external; the vague topology, continuum operator and the earlier
S/T Lifshitz estimates are not constructed here.

Replay with Lean 4.24.0 and the pinned built Mathlib dependencies:

```sh
bash verify.sh /path/to/.lake/packages
```

The runner checks and rebuilds the exact published energy-supplement
sources, then builds the spatial proof and its statement/axiom audit.
