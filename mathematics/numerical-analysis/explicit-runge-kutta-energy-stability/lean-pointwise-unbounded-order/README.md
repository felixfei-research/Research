# Arbitrarily high order with pointwise autonomous energy stability

This verifies Part I, Theorem A of [the manuscript](../proof.md). For every integer k ≥ 1, `RKUniform.partA_unbounded_classical_order_pointwise_energy` constructs one ordinary real explicit tableau with row-sum nodes and 1+(4k+1)2k stages. For each fixed initial state in a real Hilbert space and each semibounded autonomous field locally Lipschitz near that state, it fixes equilibria exactly and strictly decreases the norm from a nonstationary state for all sufficiently small positive steps. The threshold may depend on the field and the state.

The same tableau has local error O(h^(2k+2)) for the stated smooth nonautonomous IVP class (C^(2k+2) field, C^(2k+1) exact trajectory solving the equation on an interval). A smooth triangular IVP gives an actual nonzero defect of order h^(2k+2), and `RKUniform.partA_triangular_no_order_above` excludes the next local order. This is classical order exactly 2k+1, not global convergence, uniform-step stability, or repeated-trajectory stability.

## Replay

With Lean 4.24.0 and the matching official prepared dependencies pinned by the adjacent uniform certificate package, run:

```sh
LEAN_BIN=/absolute/path/to/lean bash verify-pointwise-unbounded-order.sh /absolute/path/to/.lake/packages
```

This reproduction recipe checks the compiler, exact source and adjacent lock, and clean pinned dependencies before and after a direct Lean check in a temporary directory. It requires no downloads and prints the two named axiom audits. It does not modify any existing proof or package.
