[Research](../../../README.md) / [Probability and stochastic analysis](../README.md) · [All papers](../../../catalog/index.md)

# Exact escape and finite-range laws for pushing walks on the Bethe lattice

Felix Dongting Fei · 20 December 2026 (manuscript date)

[**Paper**](manuscript.pdf) · [LaTeX](manuscript.tex) · [BibTeX](citation.bib)

For a walker on the z ≥ 3 regular Bethe lattice with independently occupied vertices except for a vacant root, using the stated local chain and neighbor selection rules and at most k consecutive obstacles, a vacancy branching process gives the exact escape probability and finite-range law. This proves the escape threshold for k ≥ 3, the critical slope conjectured for k = 2, and a power-law tail at the threshold. The result concerns the actual walk on a tree.

[Lean verification: routed finite-energy flow](lean/).

**Scope and prior work.** Bonomo–Shitrit–Reuveni ([arXiv:2405.03072](https://arxiv.org/abs/2405.03072)) and Klinger ([arXiv:2611.27386v2](https://arxiv.org/abs/2611.27386v2)) established the single-push law and identified the double-push critical density, respectively (Klinger Appendix D leaves uniqueness open). The new cases are orders k≥3, the scalar finite-range law, the actual unique order-two threshold and its conjectured critical slope. Klinger Appendix F Eq. 80 already predicted the all-order dilute trapping asymptotic, proved here. The original exact PDF was publicly available by December 21, 2026, 13:45:45 UTC ([fixed version](https://github.com/felixfei-research/Research/blob/381235fe98705423dae0817f4eca523f3e751596/mathematics/probability/klinger-pushy-bethe/manuscript.pdf)); the revised abstract makes this scope explicit.

<!-- proof packages -->

## Lean

The [complete original theorem](lean-full-paper/README.md) proves the actual escape, finite-range law and tail, threshold, critical slope and dilute law for all degrees and push orders under both conventions (131 new native proof modules /336 named audits).

- [Routing a finite-energy flow into the walkable tree](lean/README.md)
- [Complete original pushy random walk on a regular Bethe tree](lean-full-paper/README.md)

<!-- /proof packages -->
