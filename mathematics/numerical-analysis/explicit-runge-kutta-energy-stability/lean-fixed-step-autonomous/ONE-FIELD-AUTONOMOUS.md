# One small autonomous field with varying initial states

This verifies the varying-start result in Part I of [the manuscript](../proof.md). For the original real explicit tableau with row-sum nodes and the stated classical order-five test on smooth planar equations, `RKUniform.one_small_autonomous_field_with_varying_equal_norm_starts` constructs one compactly supported, semibounded C¹ autonomous field on a finite-dimensional real Hilbert space. For any prescribed ε > 0 its field norm and derivative operator norm are bounded by ε/2. There is a convergent sequence of initial states, all of squared norm 3, such that the true step strictly increases the norm at each of these states for the corresponding step size 2⁻ᵏ. This is not a fixed-initial-state result or Theorem A.

## Replay

Use Lean 4.24.0 and official prepared dependencies matching the exact lock in the adjacent `lean-uniform-certificate/`. From this folder, run:

```sh
LEAN_BIN=/absolute/path/to/lean bash verify-one-field-autonomous.sh /absolute/path/to/.lake/packages
```

The script first rebuilds the existing fixed-step file and checks its audit, then compiles the varying-start source importing the freshly built fixed-step module and checks its named audit. The varying-start source does not duplicate the fixed-step module. Its temporary directory holds all local outputs. It checks the exact compiler, sources, manifest and clean pinned dependencies before and after replay, with no downloads or changes to the package tree.
