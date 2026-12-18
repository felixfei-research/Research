# Certified rational enclosures of the finite-type online spanning tree control value

This supplement formalizes the finite approximation of the deterministic control value in [The optimal cost of an online spanning tree in random order](../proof.md), using the original small-component and giant rates, simplex, initial state, quadratic running cost and terminal penalty. The model allows arbitrary bounded measurable controls. It proves existence and uniqueness on the control horizon, and the value is the infimum of actual controlled trajectories.

For rational (h,M,\varepsilon>0) and (A\ge0), the executable functions `certifiedMeshIndex`, `certifiedGridValue`, and `certifiedRadius` compute a mesh index, the finite rational Euler minimum, and a rational error radius. `effective_rational_control_enclosure` proves that the resulting interval contains the continuous value and has width less than the requested tolerance. It derives explicit rational coefficient bounds from the original polynomial rates and costs. No efficient complexity, stochastic convergence, Poisson versus random-order comparison, or value of the stochastic limit is asserted.

The verification examples compute a one-cell grid minimum of (5/8) and, separately, a certified index (22) and radius (5187/11000000) at (K=1,h=1/100,M=A=1/10,\varepsilon=1/1000). The second example does not enumerate its very large finite control grid.

## Prepared replay

Use official Lean 4.24.0 (compiler commit `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`) and the nine exact revisions in the included `lake-manifest.json`; the Mathlib commit is `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. The package expects prebuilt artifacts at those revisions. In a disposable copy, verify both checksum lists. Set `LEAN_PATH` to the copy followed by the official package `.lake/build/lib/lean` directories. Compile each source in `AAB-CONTROL-ORDER.txt` and then `AAB-EFFECTIVE-ADD-ORDER.txt` with `lean -j1 -s65536 -o MODULE.olean MODULE.lean`. The two `Verify` modules display exact types and axioms. This package is additive to the earlier cheapest-mark result.
