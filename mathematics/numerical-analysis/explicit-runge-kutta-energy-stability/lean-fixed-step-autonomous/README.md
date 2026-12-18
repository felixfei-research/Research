# Fixed-step autonomous and nonautonomous Runge–Kutta stability

`RKUniform.rk_fixed_step_autonomous_iff_nonautonomous` verifies the fixed-step equivalence in Part I, Theorem B of [the manuscript](../proof.md). Fix h > 0 and L > 0. The original real explicit tableau has row-sum nodes c = A1 and satisfies the following scalar local-order assumption: for every smooth scalar nonautonomous equation and every solution near time zero, the true one-step error is bounded by B h³ for sufficiently small positive h, with B allowed to depend on the equation and solution.

In every real Hilbert space, one-step norm nonincrease for all semibounded autonomous fields with state Lipschitz bound L is equivalent to one-step norm nonincrease for all semibounded nonautonomous fields with the same state Lipschitz bound uniformly in time. No time regularity is assumed in the latter class. The nontrivial direction constructs a smooth compactly supported autonomous counterexample when the reduced certificate fails, and uses exact step equality with the original tableau.

This is not Theorem A, the separate one-field result with varying initial states, or a general time-consistency claim.

## Replay

Use Lean 4.24.0 and official prepared dependencies matching the exact lock in the adjacent `lean-uniform-certificate/` package. From this folder, run:

```sh
LEAN_BIN=/absolute/path/to/lean bash verify-fixed-step-autonomous.sh /absolute/path/to/.lake/packages
```

The verifier checks the compiler, the existing lock and pinned dependency revisions and cleanliness, and the exact source. It compiles the standalone source to a temporary directory and checks the named theorem's axioms. It does not fetch dependencies or modify the package tree.
