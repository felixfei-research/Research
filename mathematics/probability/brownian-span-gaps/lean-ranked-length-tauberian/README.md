# Ranked Brownian span gap and component lengths

This supplement formalizes the ranked-length and ratio conclusions in Part III, Section 5 of [Accumulation, Boundary Dimension and Ranked Gaps in the Brownian Span Set](https://github.com/felixfei-research/Research/blob/e4c62d9ffce175f9f0720703e0eb10d618a15f4c/mathematics/probability/brownian-span-gaps/proof.md). It derives convergence in probability of the squared-rank-scaled lengths for both classes to (κ₊L/2)² and (κ₋L/2)², respectively, and convergence of their ratio to (κ₊/κ₋)². The Lean arrays are indexed from zero, so their physical ranks are n+1.

The proof computes the measure of the forward-exit set of disjoint interval components as their truncated-length sum, and treats the omitted tail at the relative endpoint 1. It derives exact strict-threshold counts and finite-difference bounds for summable ranked lengths, then uses countable subsequence extraction and rational threshold inversion for the random limit. The two classes need not be independent.

Inputs are the first-line Brownian truncated-mass convergences in the manuscript, existence of the two measurable ranked length arrays, and almost-sure positivity of the common limit L. This supplement does not prove the Brownian local-time or crossing convergence, nondegeneracy of L, or Parts I and II.

## Verify

Use Lean 4.24.0 and built Mathlib dependencies at the revisions in `lake-manifest.json`.

```sh
bash verify.sh /path/to/.lake/packages
```

The verifier checks source hashes, builds in a fresh directory, and prints five theorem statements and axiom audits.
