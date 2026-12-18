# Equality in the Hermite bound for the Gaussian Wasserstein problem

This Lean supplement verifies the variational equality statement of [Sharp Wasserstein CLT Coefficients, Part II, §3](https://github.com/felixfei-research/Research/blob/3580502ff3554cd7077c998b06125a24e83efb70/mathematics/probability/sharp-wasserstein-clt-coefficients/proof.md), by Felix Dongting Fei.

For a positive-dimensional finite-dimensional real inner product space, any symmetric third tensor, and every finite real exponent p ≥ 2, the Hermite field belongs to the actual standard-Gaussian Lᵖ class and has the manuscript's distributional source. It minimizes the Lᵖ norm among all Lᵖ fields with that source if and only if (p=2) or the tensor is a scalar multiple of the third tensor power of a unit vector. The scalar may be zero. The competitors need not be smooth, continuous, or compactly supported. The proof derives the curl obstruction from actual compact smooth variations and proves optimality by smooth potential approximations and Gaussian integrability.

This supplement does not establish the CLT limit, the value's identification with a dual supremum, or the torus and arithmetic results in the other parts.

Use official Lean 4.24.0 and prepared dependency builds at the commits in `DEPENDENCIES.txt`:

```bash
LEAN_BIN=/path/to/lean bash verify.sh /path/to/.lake/packages
```
