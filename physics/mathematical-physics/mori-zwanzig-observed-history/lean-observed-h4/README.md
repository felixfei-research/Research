# The closed observed equation for a finite-dimensional observation space

This Lean supplement verifies §4.2, Theorem 3, equation (H.4), for finite-dimensional observed space and arbitrary ambient complex Hilbert space. The auxiliary feedback operator is constructed from the original graph equation, with no raw orthogonal generation assumption; the same causal operator works for every initial state and finite positive time horizon. The closed equation has a unique observed history on that horizon. It equals the time primitive of the actual compressed orbit, with derivative (P U(t)a), and the initial hidden source vanishes if the initial state lies in the observed subspace.

A zero-initial (H^1) history on the time window is represented by the continuous primitive of an (L^2) derivative. For a candidate with this derivative representation and the prescribed forcing, satisfying the a.e. feedback equation is equivalent to matching the actual integrated observed orbit at every time in the closed window. The (L^2) representatives may be extended by zero outside the window; the causal operator depends only on the input up to the comparison time. The full integrated reconstruction (H.5) is not included.

## Replay

First follow the exact [finite-observation §4.1 supplement](https://github.com/felixfei-research/Research/tree/2153db320cbc10c94ef8a0e38bfe3a584e00c857/physics/mathematical-physics/mori-zwanzig-observed-history/lean-feedback-lemma41) replay, using its two exact P.12 prerequisites. Set `LEAN_BIN`, `MATHLIB_PACKAGES`, `P12_BASE_OLEANS`, and `P12_UNIVERSAL_OLEANS` as there. Set `FEEDBACK_SOURCE` to that exact §4.1 source directory and `FEEDBACK_OLEANS` to its verified replay output directory. Then run:

```bash
./replay-observed-h4.sh
```

The runner only builds this supplement in a new temporary directory. The verifier prints exact theorem signatures and their axiom dependencies.
