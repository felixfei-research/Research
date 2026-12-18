# Lean certificate for the rational pentagon

This supplement reproduces the exact rational calculation used for the `m = 3` pentagon example in *Sharp lower bound and a square-bound counterexample for the planar flat-floor Sylvester problem*.

It checks the directed edge tests, the two normalized floor vertices, the signed shoelace area before and after normalization, and the strict numerical comparison between the paper's lower-bound expression and the square value `5/36`. It does not formalize the convex-hull geometry, the probability lower-bound argument, or the exact pentagon probability.

With Lean 4.24.0 (no Mathlib required), run:

```sh
lean SylvesterPentagon.lean
```

The file includes theorem and axiom audits. The closed rational computations are checked by Lean's kernel.
