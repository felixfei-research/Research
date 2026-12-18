# Cheapest marks in the online spanning-tree control problem

This supplement verifies the lower-control substitution in §3 of *The online spanning tree problem in random order*. For a measurable acceptance function α with values in [0,1] on [0,M], the threshold control at θ=∫₀ᴹ α(a) da is admissible and has the same mass. Its first-moment cost is θ²/2 and no greater than the original cost. The threshold attains that minimum, including at θ=0 and θ=M.

This is the scalar continuum optimization in the lower-limit argument. It does not verify the controlled state dynamics, probabilistic convergence, or the spanning-tree limiting cost.

Run `bash verify.sh` with Lean 4.24.0. The verifier builds against the committed Mathlib dependency lock and checks the two theorem audits.
