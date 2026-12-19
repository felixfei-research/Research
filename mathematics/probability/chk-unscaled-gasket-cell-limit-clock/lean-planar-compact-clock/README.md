# Planar compact-cell clock

This formalization covers the two-dimensional branch of the [compact-cell clock theorem](https://github.com/felixfei-research/Research/blob/82e1169311bdd407f5c916326893e55103bb51a6/mathematics/probability/chk-unscaled-gasket-cell-limit-clock/proof.tex#L74). The triangular-cone capacity satisfies c₂(R) log R → π/√3. The physical clock limits are ρₗ/log l → 3√3/π and τₗ log l → π/(3√3).

The capacity uses the same nonnegative simplex cone and unit-edge Dirichlet form as the higher-dimensional supplement. The proof identifies the six lattice neighbors, reindexes ordered to unordered edges, and establishes the triangle-sum energy identity with its boundary correction. For the lower bound the actual piecewise affine interpolant has a controlled value at radius two and vanishes beyond R+1. A weighted square gives the sharp radial lower bound. For the upper bound the actual clipped-log sample is admissible; the three radial regions are integrated and the boundary edges are controlled separately. No planar capacity coefficient or rate is assumed.

The analytic inputs, explicit in PolarRayRules and P1TrialGeometricBounds, are polar integration of the finite piecewise affine mesh, the one-dimensional absolutely continuous radial restrictions and their directional derivative bounds, and classical pointwise P1 interpolation estimates for the clipped logarithm (regular-region Taylor and inner/outer slope bounds). The original finite trace, harmonic data and off-port equilibration enter through the existing PhysicalCellInput. This result does not construct the infinite process or prove path convergence.

## Replay

Use Lean 4.24.0 with a built Mathlib checkout at the commit in mathlib-revision. Set MATHLIB_ROOT and run ./verify. The runner reads the nine unchanged public modules from the adjacent lean-higher-dimensional-compact-clock directory, or from CHK_REFERENCE_DIR, verifying their Git blob IDs first. LEAN_PACKAGES_DIR optionally selects an existing build cache. Compilation takes place in a fresh temporary directory.
