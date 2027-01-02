[Research](../../../README.md) / [Theoretical computer science](../README.md) · [All papers](../../../catalog/index.md)

# Communication lower bounds for edit distance beyond the Ulam metric

Felix Dongting Fei · 2 January 2027

[**Paper**](edit-distance-randomized-communication.pdf) · [LaTeX](edit-distance-randomized-communication.tex) · [BibTeX](citation.bib)

Worst threshold, not every fixed threshold.

## Abstract

For binary strings of length $d$, let $\CC_d(\alpha)$ be the worst-threshold randomized two-party communication complexity of distinguishing edit distance at most $s$ from distance greater than $\alpha s$. We prove \[ \alpha(\CC_d(\alpha)+10)\ge \exp\bigl(\Omega(\sqrt{\log d\,\log\log d})\bigr) \] for $\alpha\ge1$ and all sufficiently large $d$. In particular, for a fixed sufficiently large bit budget, the logarithmic order of the optimal approximation is $\Theta(\sqrt{\log d\,\log\log d})$, matching the scale of the Ostrovsky--Rabani upper bound. At fixed approximation the general edit metric is strictly harder than the Ulam metric: the former requires superpolylogarithmic communication, while the latter admits constant-factor polylogarithmic sketches. We use the recently constructed finite word trees with nested periods, and introduce a random inexpensive displacement that suppresses all Fourier modes detecting a large displacement. Bounding the resulting hard distributions on rectangles gives the communication lower bound without restricting the protocol to a metric embedding or to sketches.
