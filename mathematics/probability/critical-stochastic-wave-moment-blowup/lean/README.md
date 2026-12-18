# Critical stochastic wave equation: deterministic spherical mild propagation

This Lean development checks the deterministic construction used in [the article](https://github.com/felixfei-research/Research/blob/3e8be7c4b92ef312a0936a91a7d2d2dd871c0db3/mathematics/probability/critical-stochastic-wave-moment-blowup/proof.tex) (source blob `4318416f62520a0b39a877531f36e78f2665e3fb`), in “A positive deterministic dual test” and the positive-series comparison in “Deterministic growth from a Rayleigh quotient.”

The explicitly parameterized three-dimensional positive sphere kernel has mass equal to its nonnegative radius and is carried by the sphere. For continuous bounded nonnegative potentials, its Duhamel iterates satisfy the factorial estimate and sum to the unique bounded continuous mild solution on every finite nonnegative time slab with constant free term one. The velocity series for bounded continuous nonnegative data is summable and obeys the stated comparison with the displacement series.

This does not identify the parametrized measure with independently defined Euclidean surface measure, establish the differential wave equation or its spectral correspondence, or formalize Gaussian/Wick contractions or the stochastic blowup theorem.

With the pinned Lean toolchain, run `lake exe cache get`, then `bash verify.sh`.
