[Research](../../../README.md) / [Probability and stochastic analysis](../README.md) · [All papers](../../../catalog/index.md)

# Zwart’s Problem 1: heavy-traffic limit for finite-variance symmetric queues

Felix Dongting Fei · December 17, 2026

Zwart’s 2022 Problem 1 asks for a common heavy-traffic limit across symmetric service disciplines. For an initially empty Poisson M/G/1 queue with finite service variance, the rescaled queue-length process converges to reflected Brownian motion under every symmetric positional discipline.

The proof establishes uniform state-space collapse between workload and queue length and permits arbitrary real heavy-traffic drift.

[Original problem](https://arxiv.org/html/2202.02366v1#S2) · [**Paper**](proof.pdf) · [LaTeX](proof.tex) · [Markdown source](proof.md) · [BibTeX](citation.bib)

For [Pareto service times with infinite variance](../zwart-problem-2-fixed-annular-counterexample/README.md), a fixed symmetric policy can preclude convergence of the queue-length process.

<!-- proof packages -->

## Lean

<details>
<summary>4 proof packages</summary>

- [Deterministic dyadic bounds for symmetric queues](lean/README.md)
- [Empty-start transfer in Zwart Problem 1](lean-empty-all-drift-transfer/README.md)
- [Zwart Problem 1: stationary-to-empty heavy-traffic proof on a common trace](lean-stationary-empty-common-trace/README.md)
- [Stationary state-space collapse for a symmetric queue](lean-stationary-uniform-ssc/README.md)

</details>

<!-- /proof packages -->
