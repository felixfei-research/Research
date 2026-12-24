# Critical fractional Brownian ranges: exact Hausdorff gauge and occupation identity

This [paper](../critical-fbm-hausdorff-gauge.pdf) supplement contains the
Lean proof of the critical lower bound and all-Borel occupation identity
for the original isotropic fractional Brownian law.

The complete manuscript formulation is
`CriticalRange.literal_critical_fbm_main_manuscript`.
Given a jointly measurable, almost surely continuous representation of the
original isotropic critical Gaussian law, one positive finite deterministic
constant works for every representation with the same parameters. The
choice of gauge extension away from zero does not matter. On one
probability-one event, all Borel occupation identities hold, the image
intersections are measurable for the completed Hausdorff measure, the
set of points with two distinct preimages has measure zero, and the range
of each compact positive-volume parameter set has the exact positive
finite mass given by the multiplier times its volume.

The separate lower bound
`CriticalRange.literal_isotropic_critical_fbm_range_hausdorff_positive`
provides a deterministic positive bound on each fixed compact positive-volume
parameter set. No extra local-nondeterminism, maximal, or HLY covering
hypothesis is assumed in the endpoint statements. The constant is not evaluated;
the field is assumed given as in the manuscript.

The earlier finite-window estimate,
`CriticalRange.HLYFrequencyLaw.hly_original_continuum_box_window_failure_uniform`,
is retained.

## Replay

Use the committed Lean 4.24.0 toolchain and pinned Mathlib lockfile. From this directory:

```sh
lake exe cache get
lake build
lake env lean AuditLiteralEndpoints.lean
lake env lean AuditMainManuscript.lean
```

All 99 proof modules are included as source. `BUILD-ORDER.txt` gives a
dependency order. `SHA256SUMS` pins the sources and replay inputs.
The endpoint audits use only `propext`, `Classical.choice`, and
`Quot.sound`.
