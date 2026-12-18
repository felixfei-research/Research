# Lean verification: the Xu–Schwarz finite triple sum

A supplement to [Persistence of Vicious Accelerating Walkers: the Xu–Schwarz Bound and Cone Exponents](https://github.com/felixfei-research/Research/tree/6eb4c7e/mathematics/probability/xu-schwarz-vicious-accelerating-walkers).

For strictly ordered positions and arbitrary velocities, `signedTripleSum_pos` proves that the manuscript's signed sum over ascending triples is positive for every \(N\ge3\), assuming positivity of the slopes and strict subadditivity of their reciprocals. `signedTripleSum_two` proves the sum is zero for \(N=2\). `perspective_strict_subadd` derives the reciprocal-slope hypothesis from midpoint convexity, degree-one homogeneity, strict radius monotonicity and the stated radius inequalities; `signedTripleSum_pos_of_perspective` composes the two steps.

The scope is the finite algebraic comparison. The file does not verify that the scalar killed harmonic satisfies the analytic premises, identify the triple sum with the diffusion generator, or prove statements about the SDE, semigroup, or persistence exponents.

The unchanged source passed Lean 4.24.0 with Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. Its four axiom checks report only `propext`, `Classical.choice`, and `Quot.sound`.

- Source Git blob: `b5bca087a6099d84e3dca526878f8b3440254550`
- Source SHA-256: `8ec19f89974d3ced16db175c8337308b5436eebdd83afbd70e9f4ecff6c97913`

## Replay

```sh
lake exe cache get  # optional Mathlib cache download
lake build
lake env lean XuTriple.lean
```
