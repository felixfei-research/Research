# The solid-cone ellipse metric and affine-layer failure

This is the explicit solid cone in §§2 and 5 of the [Piazzon counterexamples](../piazzon-counterexamples.md). For every interior point and affine tangent of the cone, Lean proves that a full inscribed ellipse with the given velocity exists exactly when the explicit spin-factor quadratic form is at most one. The proof constructs an ellipse and derives the necessary bound from three positive linear effects. It proves the inverse of the Jordan multiplication map and derives the metric's warped-coordinate formula.

On the cone interior, Lean calculates the inverse metric matrix and volume density, differentiates the coordinate divergence expression on the original affine coordinate, and proves that its output cannot be any affine function in every dimension at least three. This does not assume a ball eigenvalue or a warped Laplace formula, as the earlier four-point certificate did. The correspondence between the inscribed-ellipse metric and the Siciak extremal definition of Baran's metric is the cited BLMR Theorem 4.1 in the manuscript; that prior pluripotential theorem is not formalized here. Neither the Einstein claim nor the general classification of Jordan state spaces is included.

## Replay

Use an already prepared Lean 4.24.0 dependency cache matching the nine tracked revisions in lake-manifest.json. Run:

    LEAN_PACKAGES=/path/to/.lake/packages LEAN_BIN=/path/to/lean bash verify.sh

The runner compiles only these sources in disposable output, checks exact checksums and dependency/compiler pins, and verifies that all six stated audits use only standard axioms. It does not download dependencies or modify the prepared cache.
