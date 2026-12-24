# Critical fractional Brownian ranges: exact Hausdorff gauge and occupation identity

This [paper](../critical-fbm-hausdorff-gauge.pdf) supplement proves the
critical lower bound and all-Borel occupation identity for the original
isotropic fractional Brownian law. The assumptions are the finite-dimensional
Gaussian law with the specified isotropic covariance and independent
coordinates, joint measurability, almost-sure path continuity, and the critical
dimension relation. There is no additional local-nondeterminism, maximal,
or HLY cover hypothesis in the endpoint statements.

* `CriticalRange.literal_isotropic_critical_fbm_range_hausdorff_positive`: a deterministic positive lower bound for
  the exact gauge measure of the range of any fixed compact
  positive-volume parameter set, almost surely.
* `CriticalRange.HLYOriginalAllBorelBridge.original_law_hly_cover_discharges_named_external_premise`: the bounded
  HLY-type closed-ball covers are obtained from the original process law.
* `CriticalRange.HLYOriginalAllBorelBridge.literal_isotropic_critical_fbm_occupation_identity_from_original_cover`:
  a positive finite deterministic constant for the represented process law,
  and the occupation identity for all Borel parameter and spatial sets
  simultaneously on one probability-one event, including completed
  measurability of the image intersections.

The constant is not evaluated. The separate multiple-preimage null-set
assertion is not restated in the endpoint signature. The earlier
finite-window estimate,
`CriticalRange.HLYFrequencyLaw.hly_original_continuum_box_window_failure_uniform`,
is also retained.

## Replay

Use the committed Lean 4.24.0 toolchain and pinned Mathlib lockfile. From this directory:

```sh
lake exe cache get
lake build
lake env lean AuditLiteralEndpoints.lean
```

All 95 proof modules are included as source. `BUILD-ORDER.txt` records
a dependency order. `SHA256SUMS` checksums the sources and replay inputs.
The three endpoint audit declarations depend only on
`propext`, `Classical.choice`, and `Quot.sound`.
