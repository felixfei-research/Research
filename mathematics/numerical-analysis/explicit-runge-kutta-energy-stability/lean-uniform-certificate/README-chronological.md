# Chronological reduction and the uniform order bound

This Lean development formalizes the repeated-stage reduction for explicit Runge–Kutta methods and the resulting uniform order obstruction in Part II of [Energy stability and the order of explicit Runge–Kutta methods](https://github.com/felixfei-research/Research/tree/da83d38b/mathematics/numerical-analysis/explicit-runge-kutta-energy-stability).

* `mergeOne_stages` and `mergeOne_step` identify the surviving stage states and the full step after merging a repeated stage into an earlier one, for any vector field and abscissas. Columns and weights are added, not dropped.
* `exists_reduced_same_step` constructs a tableau with distinct same-time row keys and the same step on every real Hilbert space. The reduction does not delete stages just because their weights vanish.
* `exact_uniform_criterion_all_tableaux` applies the fixed-positive-radius certificate criterion to the original step via a reduced tableau. The bound concerns fields that are globally semibounded and state-Lipschitz with no required time regularity.
* `no_uniform_method_of_classical_order_five` excludes order at least five for any method in that uniformly stable class. Accuracy on smooth nonautonomous systems in the real plane already suffices for the obstruction.

This package does not assert the autonomous-only comparison, the single-field shrinking-step result, or a mapping to one particular ordering of equivalent reductions. The ten-stage order-four example is formalized separately.

To replay, prepare the compiled dependencies in the exact checked-out revisions in `lake-manifest.json` and select the compiler from `lean-toolchain`. Run `./verify-chronological.sh`. It builds seven named modules in fresh scratch, with no downloads or updates, and checks the two principal declarations and the three reduction declarations for nonstandard axioms.
