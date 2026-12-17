# Lean certificate: selected oscillator lemmas

Felix Dongting Fei · December 17, 2026

This project formalizes two ingredients of the paper's local harmonic-oscillator lower bound, with the interval inequality used to derive the whole-line result:

- `remoteCenter_step`: the energy drop from moving a distance `R` towards the center of a diagonal quadratic form whose active weights are bounded below by `τ`.
- `real_oscillator_interval`: the sharp real-scalar one-dimensional oscillator bound for C¹ functions with zero endpoint values.
- `real_oscillator_compact`: the corresponding sharp bound integrated over the whole real line for C¹ real-valued functions of compact support.

The certificate does not formalize the complex or spin-valued extension, the IMS localization limit, the exact-density recovery, or the full Coulomb Levy–Lieb theorem. It is an accompanying GitHub artifact, not part of the existing Zenodo PDF.

## Reproduce

Use the included `lean-toolchain` and `lake-manifest.json`. With Elan installed, in this directory run:

```sh
lake exe cache get Mathlib/Analysis/SpecialFunctions/Pow/Real.lean Mathlib/Tactic.lean Mathlib/MeasureTheory/Integral/IntervalIntegral/IntegrationByParts.lean Mathlib/Analysis/Calculus/Deriv/Support.lean
lake build
lake env lean OscillatorCertificate.lean
```

The four tracked input files were tested with Lean 4.24.0 (`797c613eb9b6d4ec95db23e3e00af9ac6657f24b`) and Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. Both build and direct elaboration passed. `#print axioms` for each theorem reports only `propext`, `Classical.choice`, and `Quot.sound`; no `sorry`, `admit`, or new axiom was used.
