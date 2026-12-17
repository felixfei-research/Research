# Lean certificate: the branch-mass obstruction

Felix Dongting Fei · December 17, 2026

- `NonMongeCoulombN3.branchSelection_null` proves that all selected central sets have zero base measure when their source mass is at least one third and their outer-image mass is exactly one sixth, under measure preservation and the stated measurability and finiteness assumptions.
- `NonMongeCoulombN3.noFullBranchSelection` applies this contradiction to the four choices in the paper: no such selection can cover a central set of positive base measure.

This verifies the measure-theoretic selection step with its stated mass hypotheses. It does not formalize the Coulomb contact geometry, prove those mass hypotheses from geometry, or verify the semiclassical remainder estimate. The underlying classical construction is credited to [OpenAI's original preprint](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/A-counterexample-to-the-Monge-ansatz-for-the-three-marginal-Coulomb-cost-September-25-2026/paper.pdf).

## Reproduce

The package locks Lean `4.24.0` and Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` along with transitive dependencies. Run:

```sh
lake exe cache get Mathlib/MeasureTheory/Measure/Map.lean Mathlib/Tactic.lean
lake build
lake env lean BranchMassCertificate.lean
```

Both verification commands passed; `#print axioms` lists only `propext`, `Classical.choice`, and `Quot.sound` for each theorem. No `sorry`, `admit`, or added axiom is used.
