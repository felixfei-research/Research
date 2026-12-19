# Strict survival and the integrated-walk meander endpoint

This Lean supplement checks the transfer yielding Eq. (1) for the actual
strictly killed integrated random-walk kernel. At admissible reachable
starts and at the origin, the surviving mass times the fourth root of
time converges to the positive `κ V` normalization, and the conditional
scaled endpoint converges on every bounded continuous real test to the
specified Brownian meander endpoint law. The kernel applies the increment
before testing strictly positive height. The origin proof uses the actual
positive first-increment kernel and dominated convergence.

The checked argument uses the companion killed-profile estimates and
positive harmonic normalization; the manuscript's preceding weighted
tail and wall-slab bound (8) and all-start survival bound (9); its
Brownian boundary asymptotic (10), including either velocity sign; and
ordinary fixed-split killed Donsker convergence on compact deterministic
starts. The latter is unconditioned at fixed positive split time and
does not supply discrete survival asymptotics or a discrete conditioned
entrance law. These analytical inputs are explicit hypotheses, not
reproved here. This is not a conditioned path theorem.

Replay with Lean v4.24.0 and built Mathlib revision
`f897ebcf72cd16f89ab4577d0c826cd14afaafc7`:

```sh
LEAN="$(command -v lean)" MATHLIB=/path/to/mathlib ./verify.sh
```

The runner checks and rebuilds the seven exact sources from the sibling
`lean-positive-harmonic-normalization/` package (override location with
`PROVIDER` if needed), then builds the transfer and prints its theorem
statement and axiom dependencies.
