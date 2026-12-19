# Genuine random-order auxiliary control limit

This Lean supplement formalizes the convergence of the genuine random-order auxiliary value to the deterministic control value in [Random-order control and comparison](../proof.md). The finite model uses independent uniform arrival clocks and prices for genuine unordered edges of the complete graph, feasible chronological decisions, the small-component cutoff and the freely pooled large-component class.

- `genuine_uniform_clock_auxiliary_value_limit` proves the limit for every fixed horizon `0 ≤ h < 1`, cutoff `K ≥ 1`, price cap `M ≥ 0`, and penalty `A ≥ 0`. It uses the actual paid total and the exact penalty `A(componentCount - 1)/n`, with no terminal spanning constraint.
- `genuine_expected_lower_quantitative` and `threshold_expected_upper_quantitative` give the two expectation comparisons (using the closely related small-component penalty). `terminal_gap_at_most_one` bounds the difference between the two penalties by `A/n`.
- `genuine_auxiliary_mixture_inf_eq` proves that independent mixtures of admissible decisions with integrable conditional expected cost do not change the infimum.

Run `./verify.sh /path/to/prepared/.lake/packages` with Lean 4.24.0 and the pinned dependency cache. The optional second argument is the directory containing the deterministic-control supplement; by default the verifier finds the sibling `lean-deterministic-control`. It checks the exact published provider files and the dependency pins, builds in a fresh temporary directory and prints the theorem statements with their axiom audits.

The supplement does not formalize the Poisson auxiliary limit or conclude the final optimal spanning tree limit and repair comparison.
