[Research](../../../README.md) / [Information theory](../README.md) · [All papers](../../../catalog/index.md)

# Quasipolynomial-Time Sparse Population Recovery from Synchronization Traces

Dongting Fei · 2 January 2027

[**Paper**](sparse-synchronization-population-recovery.pdf) · [LaTeX](sparse-synchronization-population-recovery.tex) · [BibTeX](citation.bib)

## Abstract

We recover a distribution supported on at most $k$ words of length $n$ over a finite alphabet from independent deletion and substitution traces, with arbitrary population weights and no minimum-mass assumption. For a fixed full-row-rank substitution channel and a fixed positive retention probability, both the number of traces and the bit complexity are bounded by \[ \exp\!\big(O(k^2\log^3(n+2)(1+\log\log(n+4))^6+k\log(k+1))\big)\, \poly(1/\varepsilon) \] for total variation accuracy $\varepsilon$. For binary hidden-block channels with distinct emission laws, common length distribution and exponential tails, the resource bound is $\exp(O(k^2\log^5(n+2)))\poly(1/\varepsilon)$, even if the expected signed counts coincide; the bit-time statement uses efficient access to block moments. In particular, the algorithm remains quasipolynomial for polylogarithmic support. Rank deficiency gives indistinguishable populations of bounded support, so full row rank is also necessary for learning all finite-sparse populations. The construction converts each received trace into conditionally independent, more heavily corrupted views, extracts the individual low-order trace statistics by a stable one-dimensional moment decomposition, and applies the quasipolynomial single-word decoder. For hidden blocks, the mixed-view statistics are obtained by quantitative linear inversion, without actually splitting the block trace.
