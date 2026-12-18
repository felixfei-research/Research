# Theorem 6: the all-time conditional-operator bound

These extensions verify (P.6) for the original finite-state completion on the stationary weighted centered Hilbert space, assuming strictly positive label marginals and the manuscript decay and Lipschitz hypotheses. The formalization transports this space isometrically by multiplication by √π; the conditional operator divides the stationary joint average by π and preserves the centered subspace. Equality with the exact Poissonized taper operator is proved by its centered correlations. Both bounds hold for all nonnegative times. State-count asymptotics, total-variation conversion and path laws are not included.

Keep the existing sources and Lean 4.24.0 / Mathlib lock. In a clean `lean-positive-completion` directory with these files run `lake build`, then:

```sh
lake env lean -o .lake/build/lib/lean/MZQuantitative.olean MZQuantitative.lean
lake env lean -o .lake/build/lib/lean/MZConcreteOperator.olean MZConcreteOperator.lean
lake env lean MZConcreteAudit.lean
```
