# Sufficient certificate for uniform explicit Runge–Kutta energy stability

This Lean development checks the sufficiency direction of Theorem 2, Part II, of [the paper](https://github.com/felixfei-research/Research/blob/da83d38b/mathematics/numerical-analysis/explicit-runge-kutta-energy-stability/proof.md) (proof blob `cbea184ff4a02f047edc583b4d14f63d3c77cd7e`).

`RKUniform.sufficient` is for any given finite strictly lower triangular real tableau with prescribed sample times, including an already reduced tableau. Given nonnegative output weights, the paper’s positive-semidefinite certificate for the unordered equal-time pairs, a semibounded state-Lipschitz nonautonomous field, and the stated step restriction, the actual recursive step cannot increase the norm in a real inner-product space. The proof derives the energy identity and same-time stage inequalities; it does not assume a stage Gram constraint.

This supplement does not formalize stage merging, necessity, Gram realization, or the order ceiling. Verify with the pinned Lean toolchain: `lake exe cache get`, then `bash verify.sh`.
