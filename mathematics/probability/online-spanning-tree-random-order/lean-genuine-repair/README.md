# The genuine-offer repair bound for online spanning trees

This supplement formalizes Section 4, [A repair rule for genuine offers](../proof.md#a-repair-rule-for-genuine-offers),
of *The optimal cost of an online spanning tree in random order*, proof
blob `b6db5567df3323784a426381c5d9079b85fb78ff`.

The endpoint `AABRepair.genuine_random_order_repair_tree` uses independent
conditional Bernoulli eligibility on each fixed cut after freezing a starting
history. It verifies the actual safeguarded acceptance policy on the finite
graph, with all later offers still present in the unseen graph. From a
safeguarded starting forest it always ends with a spanning tree, and its
expected additional cost is at most
`C* E[R₀] / (n η) + costError(η,n)`. Here `R₀` is the initial number of
components minus one, `η` is the fixed reserve, and `costError(η,n) → 0`.
The formal proof selects the dyadic horizon, derives the balanced
component-cut estimate and all-cut Chernoff union bound, controls accepted
cost by the actual change in component count, and bounds the final
safeguard-only stage. One explicit constant and error are formalized.

The original arrival-model facts are explicit inputs: the conditional
remaining-offer law and tower identity, the eligibility probability
`b/(2nδ)` for each genuine unseen edge and its fixed-cut independence,
and the classical multiplicative lower tail of the binomial count on one
fixed cut. The formalization derives the all-cuts probability and adaptive
residual contraction rather than assuming either. It does not construct a
regular conditional law for the original continuous sample space, and it
does not establish the Poisson/random-order common optimal-cost limit.

Use Lean 4.24.0 with the committed exact Mathlib and transitive dependency
pins. With the prepared compiled dependency checkout directory:

```sh
LEAN_BIN=/path/to/lean bash verify.sh /path/to/.lake/packages
```

The verification checks every source hash, compiles in a disposable location,
and checks the displayed theorem signatures and axiom closures.
