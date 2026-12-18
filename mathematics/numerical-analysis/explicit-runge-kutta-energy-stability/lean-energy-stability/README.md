# Ten-stage Runge–Kutta one-step energy stability

This Lean development proves the real and complex one-step energy-stability result of Part III, Sections 1–3 of [the article](https://github.com/felixfei-research/Research/blob/a913ab57db1a1fc167eabfc3b1939c1e83059d9e/mathematics/numerical-analysis/explicit-runge-kutta-energy-stability/proof.md) (proof blob `cbea184ff4a02f047edc583b4d14f63d3c77cd7e`).

The theorem `RK10.energy_stable` uses the article’s exact signed ten-stage coefficients and recursively evaluates the stages. For any nonnegative step length and any nonautonomous semibounded field whose state slices share a Lipschitz bound, it proves that the norm does not increase when the step length times that bound is at most 1/2048. Neither temporal regularity nor finite dimension is required. The coefficient identities, stage Lipschitz estimate, Gram lower bound and energy identity are proved, not supplied as hypotheses.

The proof checks that the abscissas equal the tableau row sums. The theorem `RK10.energy_stable_complex` obtains the complex stability conclusion by restricting scalars to the real inner product and using the real part of the given complex pairing. Classical order and the upper-bound and obstruction theorems in Parts I–II are outside scope.

With the pinned Lean toolchain, run `lake exe cache get`, then `bash verify.sh`.
