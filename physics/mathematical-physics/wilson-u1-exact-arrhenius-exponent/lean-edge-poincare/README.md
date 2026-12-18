# Wilson U(1): Poincaré upper bound for the original edge Gibbs measure

This formalizes the upper-bound direction of Eq. (1) in the [manuscript](../proof.md). For each square torus of side L ≥ 2 with M = L² plaquettes and each β ≥ 0, the actual normalized edge-angle Gibbs law has gauge-invariant Poincaré constant at most 3π² M² exp(2β) on C¹ periodic tests. This is stronger in its polynomial area prefactor than the manuscript's CM⁴ exp(2β). The final theorem, `WilsonUpper.actual_Wilson_edge_poincare_area`, uses the variance of the edge observable and the integral of the sum of squared derivatives in every edge direction. The derivative is that of the same observable's real-coordinate periodic lift; the theorem proves this derivative descends to the compact edge torus.

The proof verifies exact compact Haar and Gibbs pushforwards, gauge-fiber descent and derivative invariance, bounded explicit unit-coordinate lifts, the chart chain rule and the integrated edge-gradient comparison. On the quotient it proves the weighted single-coordinate inequality, product variance tensorization and transfer under the omitted plaquette tilt, and identifies real representative and compact quotient Gibbs laws. The two periods have uniform reference measures, and the omitted curl is exactly the negative sum of the independent curls.

This proves only the upper direction. It does not prove the lower parity bound, the two-sided Arrhenius law, or any time-dependent SDE claim.

## Replay

Use Lean 4.24.0 and an already prepared dependency cache at the nine locked revisions. The standalone replay uses the exact existing [WilsonTorusLift.lean](../lean/WilsonTorusLift.lean) (Git blob `23e769a5c9798ce7ce9ca7b1dbed2de5ce23be81`). Override its location with `WILSON_TORUS_LIFT` if needed.

    LEAN_PACKAGES=/path/to/.lake/packages LEAN_BIN=/path/to/lean bash verify.sh

The script checks the compiler and dependency pins, checks source checksums before and after replay, and compiles the old lift and these sources in disposable output. It requires the seven named audits to report only the standard axioms. It performs no downloads and does not write to the supplied cache. This is a direct Lean replay, not a clean Lake build.
