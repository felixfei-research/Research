# Empty-start transfer in Zwart Problem 1

This supplement verifies the empty-start, all-real-drift argument in §4 of the [manuscript](https://github.com/felixfei-research/Research/blob/cdf48f98ef918ca572bc51d901464526b2aa1898/mathematics/probability/zwart-symmetric-queues-heavy-traffic-problem-1/proof.md). The declared inputs are stationary uniform state-space collapse from §3, the exponential initial workload and Gaussian independent net-input endpoint limits, the standard strong Markov reset at the first empty time, measurable queue traces, and the workload functional limit and identity time-change bound in the chosen path metric. The stationary estimates, stochastic queue and Brownian constructions, workload FCLT, and Skorokhod metric construction are not repeated.

The proof derives a stationary launch probability bounded away from zero, using the correctly normalized endpoint laws, independence, and the absence of negative jumps before reflection. It transfers stationary collapse after restart on a deterministic longer horizon. It constructs the marked Poisson path law from the Poisson count and the independent uniform times and marks given the count. With the same trace rule under both rates it proves the exact path likelihood and its second moment, then transfers the empty-system collapse to all actual rates. Finally it joins the queue and workload limits on bounded Lipschitz path tests, with the exact reflected Brownian coefficients (-\beta/e) and (2/e), where (e=\mathbb E[S^2]/(2\mathbb E[S])).

With Lean 4.24.0 and the pinned compiled Mathlib package directory, run:

```sh
bash verify.sh /path/to/.lake/packages
```

The verifier displays the theorem statements and their axiom dependencies.
