[Research](../../../README.md) / [Probability and stochastic analysis](../README.md) · [All papers](../../../catalog/index.md)

# Zwart’s Problem 2: failure of a heavy-traffic process limit for symmetric queues

Felix Dongting Fei · December 17, 2026

In 2022, Zwart described a heavy-traffic limit problem he had pursued for twenty years. A single fixed symmetric positional discipline gives a counterexample to universal process convergence, even though the queue-length distribution at each fixed time is independent of the discipline for an initially empty queue.

For every exact Pareto service-time index in $(1,2)$ and every strictly subcritical drift parameter, the construction alternates processor sharing and preemptive-resume last-come-first-served across queue-length bands. The rescaled queue-length process fails to converge in the local Skorokhod $J_1$ topology. This does not imply failure of tightness.

[Original problem](https://arxiv.org/html/2202.02366v1#S2) · [**Paper**](proof.pdf) · [LaTeX](proof.tex) · [Proof guide](proof.md) · [BibTeX](citation.bib)

The [finite-variance theorem](../zwart-symmetric-queues-heavy-traffic-problem-1/README.md) gives a reflected Brownian limit for every symmetric positional discipline.

<!-- proof packages -->

## Lean

- [Finite annular replay](lean/README.md)
- [One fixed annular discipline and failure of the heavy-traffic limit](lean-fixed-positional-nonconvergence/README.md)
- [Killed local-time roughness and the processor-sharing clock](lean-killed-localtime-roughness/README.md)

<!-- /proof packages -->
