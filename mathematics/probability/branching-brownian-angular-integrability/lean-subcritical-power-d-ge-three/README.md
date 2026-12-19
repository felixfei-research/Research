# Subcritical angular integrability in dimensions at least three

This package verifies the d≥3 clause of Theorem 1 of [the paper](../proof.md).
On one almost-sure event the actual angular derivative-martingale density belongs to Mathlib MemLp for every real 1≤p<(d−1)/(d−2). The proof instantiates the adjacent convergent critical-test theorem with the fixed weight (max(1,y))^4, proves its convergence criterion and Potter bound, then derives pointwise power domination and the simultaneous Lᵖ conclusion. The existing projected BBM, Brownian, radial-crossing/no-crossing and joint-limit inputs remain explicit; no construction of branching Brownian motion, d=2 assertion or new critical divergence proof is included.

The verifier reuses exactly the 18 source modules in the published lean-convergent-critical-test sibling; their Git blobs and SHA256 are pinned by BuildPlan.tsv. Run ./verify.sh /path/to/.lake/packages with a prepared Lean 4.24.0 dependency cache at DEPS-PINS.txt. It validates exact compiler and source pins, builds only the listed modules in disposable scratch, and audits the named endpoint. It does not install or change dependencies.
