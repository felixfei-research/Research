# The reciprocal-Laplace rigidity step

Lean verification of the corresponding proof steps in [the manuscript](../manuscript.tex).

At the physical Brownian exponent α=1/3, the exact normalized mixed fractional moment products give both reciprocal slope inequalities and the strict slope-ratio contradiction. The proof uses the infimum and supremum of the entire positive derivative range, the actual derivative mean-value envelope, and the linear lower Laplace bound to eliminate the intercept. Given the stated moment envelopes, derivative bounds and Laplace equation, it proves the actual transform L(s)=a/((1+c₊c₋)s) for every positive s.

The underlying profile extraction and positive convolution equation, analytic moment representations and Beta integral bounds, evaluation of the particular Gamma product, Laplace uniqueness and the full vague and Cesàro convergence remain external.

Replay using Lean 4.24.0 and Mathlib at revision `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`:

```sh
lake env lean -o BrownianReciprocalRigidity.olean BrownianReciprocalRigidity.lean
lake env lean -o BrownianActualMoments.olean BrownianActualMoments.lean
lake env lean -o BrownianLaplaceCollapse.olean BrownianLaplaceCollapse.lean
```

[Verified statements and exact source hashes](native-audit.json).
