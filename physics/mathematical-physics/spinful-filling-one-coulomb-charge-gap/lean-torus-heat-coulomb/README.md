# Torus heat detector: Weyl expansion and Coulomb comparison

This standalone Lean supplement to [the paper](../proof.pdf) proves the
normalized periodized detector's absolutely convergent Weyl expansion
(Section 4) and its finite phase-preserving fold and Coulomb weight bound
(Section 6). The weighted bound holds for every nonnegative witness on the
nonscalar classes. This file does not identify those witnesses with the
spinful many-body mode norms or prove a charge gap.

`ActualFoldedHeatCoulomb.lean` contains the Weyl proof and the folded
comparison in one source file. The 28 included axiom audits use only
`propext`, `Classical.choice`, and `Quot.sound`.

## Replay

Use the committed Lean 4.24.0 toolchain and Lake lockfile. From this directory:

```sh
lake exe cache get
lake env lean -j 1 -M 1200 ActualFoldedHeatCoulomb.lean
```

`SHA256SUMS` pins the source and replay inputs.
