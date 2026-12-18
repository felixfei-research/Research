# Multipartite open-ball obstruction for finite polynomial separability tests

This supplement verifies the **multipartite branch of Part III** of [the manuscript](../proof.md#part-iii-open-sets-of-strictly-ppt-entangled-states-missed-by-every-finite-polynomial-list). In a finite tensor system with at least three nontrivial local factors, for any pure product projector and any open neighborhood in the full trace-one Hermitian affine space, `ChenDokovic.qCD_OpenBall_multipartite24` proves an open ball of states that are not fully separable but lie in the interior of every fixed-bipartition separable set. Every partial transpose is positive definite, including the empty cut, and every non-identically-zero member of a finite list of polynomial tests nonnegative on the separable interior in that neighborhood is strictly positive on the ball.

The proof uses the physical embedded three-qubit crossing and an actual normalized local congruence to reach an arbitrary pure product. All topology and nonzero restrictions are in full finite affine coordinates, not in the crossing section. It does not formalize the separate bipartite branch of Part III or claim that these states are entangled across a fixed cut.

## Replay

Use Lean 4.24.0 and the prepared package directory matching the lock in the adjacent `lean-multipartite/`. From this directory run:

```sh
LEAN_PACKAGES=/path/to/.lake/packages LEAN_BIN=/path/to/lean bash verify.sh
```

The runner checks the exact source objects, compiler and dependency revisions, rebuilds the unchanged adjacent modules and this supplement in a temporary directory, and verifies the named endpoint's axiom report. It does not use prebuilt manuscript modules, install anything, or write to the prepared dependency cache.
