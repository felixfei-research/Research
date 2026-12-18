# The exact uniform stability criterion for reduced explicit Runge–Kutta tableaux

This Lean supplement proves both implications of [Part II, Theorem 2](https://github.com/felixfei-research/Research/blob/da83d38b/mathematics/numerical-analysis/explicit-runge-kutta-energy-stability/proof.md) for a given already-reduced real explicit tableau. It uses the preceding `RKUniform.lean` implementation without changing it.

`RKUniform.exact_uniform_criterion_for_reduced` characterizes nonincrease of the norm at every step under the prescribed positive uniform state-Lipschitz bound by nonnegative output weights and the exact positive-semidefinite certificate (3.4). Distinct stages with the same sample time must have distinct rows. Zero-weight stages remain in the tableau. The equivalence permits arbitrary prescribed abscissas, with no temporal regularity assumption in the positive direction.

The necessity proof produces actual strictly feasible stage Grams, proves exact closed-cone separation, and turns any strictly violating Gram and radial data into growth of the actual recursively evaluated step. The smooth witness is on the real Euclidean space indexed by `Option (Fin n)`, at the given positive step size and with spatial Lipschitz constant at most the prescribed bound divided by that step size. Global semiboundedness is proved. The formal statement does not separately assert boundedness of that witness.

This supplement does not prove chronological merging of an unreduced tableau, the zero-initial-slope sentinel version of necessity, or a single fixed field with a sequence of decreasing steps. It does not replace the separate order-obstruction proof.

Use the pinned Lean compiler and the prepared, locked dependency cache in `.lake/packages`; run `bash verify-necessity.sh` from this directory. The verifier builds the exact existing `RKUniform.lean` and four supplement modules in disposable scratch and checks the named theorem axiom audits.
