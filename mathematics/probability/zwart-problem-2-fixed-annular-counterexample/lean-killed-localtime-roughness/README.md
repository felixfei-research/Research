# Killed local-time roughness and the processor-sharing clock

This supplement formalizes the positive-probability roughness argument in the section “A window statistic that distinguishes the limits” of [Failure of the heavy-traffic process limit for a fixed symmetric queue](https://github.com/felixfei-research/Research/blob/a0766733ed7a882f7c3c05a002654e601c798ec0/mathematics/probability/zwart-problem-2-fixed-annular-counterexample/proof.tex). For every 1 < α < 2 and β > (α−1)/2, it exhibits a measurable event of probability at least 1/6144 on the independent pre-hit/post-hit product law. The spatial total local-time profile and its processor-sharing Lamperti time change are not right β-Hölder at the specified interior point. The probability is conditional on the hit as in the cited construction, not a bound for the unconditioned excursion measure.

The proof uses the actual signed Kac matrix with rows (−A,A+δ−b) and (−A,A+δ), where A=W(x), δ=W(x+h)−W(x), and b=W(h). It computes the moments, proves a uniform bound for all additive shifts by symmetrizing independent copies, integrates it against the independent pre-hit law, and takes a measurable dyadic limsup without assuming independence in scale. The clock is defined as the integral of the reciprocal local-time profile; its two-sided local bounds are proved and used to transfer the obstruction.

Inputs from the paper are the killed potential and Kac moment identities for the post-hit local-time law, the pre-hit/post-hit independence of the conditional excursion representation, the scale-function asymptotic and local Lipschitz estimate, and positivity/continuity of the total profile with its local Lamperti identification. The supplement does not construct the Lévy process or excursions, prove the Kac identity or the two pure queue process limits, or establish the final fixed-policy nonconvergence theorem.

## Verify

Use Lean 4.24.0 and the Mathlib dependency revisions in `lake-manifest.json`, with their built libraries available.

```sh
bash verify.sh /path/to/.lake/packages
```

The verifier checks source hashes, builds in a fresh directory, and prints three theorem statements and axiom audits.
