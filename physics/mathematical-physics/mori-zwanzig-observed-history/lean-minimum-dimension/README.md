# Exact minimal auxiliary dimension for persistent memory modes

This Lean package verifies the minimal complex state count in [Section 6.3 of the Mori–Zwanzig manuscript](https://github.com/felixfei-research/Research/blob/f29eefa2959f0ff94a4ca611d45a7cf0b7c6fdab/physics/mathematical-physics/mori-zwanzig-observed-history/proof.md#L657), including the exact persistent-mode realization of (M.13).

For a finite collection of distinct real frequencies and prescribed finite-dimensional complex mode amplitudes, the matrix-exponential construction uses exactly the sum of their ranks. Conversely, any finite linear time-invariant realization of these modes modulo a time-integrable remainder needs at least that many states. The lower bound allows a remainder integrable on each vector, which includes the operator-integrable remainder of the manuscript. It separates modes by finite positive-time shifts and compares the dimension of their actual ranges with the competing hidden state space. The construction uses range coordinates rather than a square-root factorization.

This is the exact minimal-dimension assertion of Theorem 5 for the given persistent modes, not the analytic derivation of those modes, the uniform sharp-cutoff criterion, a real-coordinate count, or a finite-state Markov realization.

Run `lake build` with Lean 4.24.0 and the locked Mathlib revision. The final axiom audit is in `MZMinimal.lean` under `MZMemory.minimal_auxiliary_states`.
