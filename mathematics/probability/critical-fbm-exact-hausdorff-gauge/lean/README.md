# Finite-window occupation bounds for isotropic fractional Brownian motion

This [paper](../critical-fbm-hausdorff-gauge.pdf) supplement formalizes a
finite multiscale estimate for the original isotropic fractional Brownian law.
Given lower probabilities for the one-scale events and disjoint frequency
bands, it bounds the probability of simultaneous failure in the enlarged
continuum boxes, with explicit error terms. It does not formalize the
pathwise covering theorem or the all-Borel occupation identity.

The main declaration is
`CriticalRange.HLYFrequencyLaw.hly_original_continuum_box_window_failure_uniform`.
The five included axiom audits use only `propext`,
`Classical.choice`, and `Quot.sound`.

## Replay

Use the committed Lean 4.24.0 toolchain and Lake lockfile. From this directory:

```sh
lake exe cache get
lake build
lake env lean CriticalRange/ActualOriginalContinuumBoxWindowWithVerifiedSamplerR4.lean
```

All 14 project modules are included as source. `BUILD-ORDER.txt` records
their dependency order; `SHA256SUMS` pins the sources and replay inputs.
