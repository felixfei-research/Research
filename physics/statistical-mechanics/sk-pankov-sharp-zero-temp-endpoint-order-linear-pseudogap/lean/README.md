# Two-sided bounds for the weighted inverse flow

This Lean supplement checks the inverse-flow density bounds in §5 of the [paper](../sk-pankov-sharp-zero-temp-endpoint-order-linear-pseudogap.pdf). On a positive strip it controls the Jacobian factor and gives a lower bound on a stated good event; it also proves the corresponding upper bound from the stated exponential moment.

The backward-flow relation, the central density envelope, drift bounds, and event probability and moment estimates are hypotheses. The file does not establish the central envelope, the actual terminal law, the unconditional endpoint orders or the full pseudogap theorem.

## Replay

Run from this directory with Elan and the checked-in Lake lock:

```sh
shasum -a 256 -c SHA256SUMS
lake exe cache get
lake env lean -j 1 InverseFlowWedge.lean
```

Lean v4.24.0; Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. The explicit audit is
`SKPankov.linear_wedge_from_inverse_flow`.
