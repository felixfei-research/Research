# The stationary marked compensator in the stable range

This Lean supplement formalizes the stable-range part of the signed compensated-jump limit in §5 of [One-dimensional long-jump tagged exclusion](https://github.com/felixfei-research/Research/blob/050701b82fcefa6ebccc32699982d9ac7f5a6874/mathematics/probability/one-dimensional-long-jump-tagged-exclusion/proof.md), proof blob `c19380e79509a82c9738e1f79078c885c72fa8d7`. For (3/2\leq\alpha<2), the rates are (c_+m^{-1-\alpha}) and (c_-m^{-1-\alpha}), the occupation factor is (1-\eta_s), and time (Tt) is paired with (A_T=T^{1/\alpha}).

`TaggedStable.actual_stable_compensator_levy_limit` proves that on every finite macroscopic horizon the actual time-integrated compensator converges uniformly in probability to (t\psi(\theta)). Here (\psi(\theta)) is the manuscript's signed full-line Lévy integral with numerator ((1-\rho)(\exp(i\theta x)-1-i\theta x)), rates (c_+,c_-) on the positive and negative half-lines, and denominator (|x|^{1+\alpha}). The proof integrates the exact right-endpoint step function, derives the envelope at zero and infinity, and applies dominated convergence to the singular half-line Riemann sums. Both halves are then identified with the integrable full-line formula. The expectation of the integrated compensator is proved equal to its deterministic marked mean. The centered path bound uses (q=(\alpha+2)/2), the summable squared jump envelope, and a measurable integrable random upper bound with expectation controlled by a constant times ((TH/A_T^q)^2\to 0).

The stochastic inputs are jointly measurable binary occupations with the stationary Bernoulli product marginals of parameter (\rho) at each deterministic time (pairwise independence within each sign is sufficient). This supplement does not construct the exclusion process, prove the exponential martingale or drift estimate, or assert any Skorokhod (J_1) convergence.

## Prepared replay

Use official Lean 4.24.0, the exact pinned packages and prepared artifacts in the lock, and the [existing exponent-two provider](https://github.com/felixfei-research/Research/tree/050701b82fcefa6ebccc32699982d9ac7f5a6874/mathematics/probability/one-dimensional-long-jump-tagged-exclusion/lean-stationary-alpha-two).

```sh
bash verify.sh /path/to/prepared-lake-project/.lake/packages /path/to/lean-stationary-alpha-two
```

The runner verifies source hashes, the provider's eight exact source files, and package pins. It builds in scratch and audits the five named endpoints.
