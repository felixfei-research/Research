# Subcritical equality and intermediate zero-distance fibers for jointly smooth lift paths

This additive supplement narrows the coordinate path classes used in the [piecewise-C¹ Lean model](README.md). A path is still finitely glued from periodic smooth diffeomorphism lifts. On each closed leg the lift and the log-Jacobian and its two indicated partial derivatives admit jointly (C^\infty) extensions; the real central coordinate admits a (C^\infty) extension. Local values, classical derivatives, Fourier length and the Bott central velocity are the same as in the piecewise-C¹ model. The extensions specify coordinate regularity, not new geometric paths or a modified length.

For these two independently defined smaller path classes, Lean checks:

- `VirasoroDistance.actual_smooth_circle_distance_equality`: the Bott length infimum equals the base length infimum for any two projected smooth circle diffeomorphisms, arbitrary real centers, and `0 ≤ s < 3/2`.
- `VirasoroDistance.actual_smooth_intermediate_central_fibers`: for `1/2 < s < 3/2`, the Bott distance is zero exactly when the two projected circle diffeomorphisms agree.

The proof constructs the paper's horizontal lifts in this class. The actual compact-angle integral is shown smooth by repeated differentiation, and the explicit three-leg wave loops, reversals, and Bott right translations are shown to retain the indicated smooth extensions. The zero-distance classification uses the already checked pointwise Fourier displacement bound to separate different base endpoints. Neither infimum identification with an abstract Fréchet mapping-space group nor base-distance vanishing for `s ≤ 1/2` is claimed.

## Replay

Use the prepared Lean 4.24.0 pinned package cache described in [the base supplement](README.md). The runner builds the exact existing source inputs and these new modules directly in disposable scratch and checks six named audits. It does not download or modify the package cache. `VIR_DISTANCE_DIR` can point to a byte-identical piecewise-C¹ source directory when reviewing detached inputs.

    LEAN_PACKAGES=/path/to/.lake/packages LEAN_BIN=/path/to/lean bash verify-jointly-smooth.sh
