# The stationary marked compensator at exponent two

This Lean supplement formalizes the signed compensated-jump limit in §5 of [One-dimensional long-jump tagged exclusion](https://github.com/felixfei-research/Research/blob/cf97131bcd6fdb7a91112304cdd2b169fb7c1e7b/mathematics/probability/one-dimensional-long-jump-tagged-exclusion/proof.md) (proof blob `c19380e79509a82c9738e1f79078c885c72fa8d7`). It uses the actual absolute-convergent series with positive and negative displacement rates (c_+m^{-3}), (c_-m^{-3}), occupancy factor (1-\eta_s), and (A_T=\sqrt{T\log T}).

For each finite horizon (H\geq 0), the compensator converges uniformly in probability on ([0,H]) to (-t\theta^2(1-\rho)(c_++c_-)/4). The proof derives the deterministic expectation exactly, and bounds the squared centered paths simultaneously by a measurable integrable nonnegative random variable with expectation at most a fixed constant times (H^2(T/A_T^2)^2). The rate follows from the physical marked series, the finite complex Bernoulli variance identity and dominated convergence, then one-dimensional Hölder, Fubini and Markov inequalities. The limiting mean uses explicitly derived Taylor and tail bounds and the harmonic-logarithmic factor (T\log A_T/A_T^2\to 1/2).

The stochastic inputs are the jointly measurable binary occupations and Bernoulli product marginals of parameter (\rho) at each deterministic time (pairwise independence within each sign is sufficient). The supplement does not construct the stationary exclusion process or prove the exponential martingale, drift, path tightness, or Skorokhod (J_1) limits. It does not cover (\alpha<2).

## Prepared replay

Use official Lean 4.24.0 and the pinned prepared Mathlib package checkouts and build artifacts recorded in `lake-manifest.json`.

```sh
bash verify.sh /path/to/prepared-lake-project/.lake/packages
```

The verifier checks the toolchain and package pins and source checksums, compiles the eleven modules in fresh scratch, and audits the four named endpoints. No previously published Lean files are required.
