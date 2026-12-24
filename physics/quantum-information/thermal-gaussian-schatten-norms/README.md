[Research](../../../README.md) / [Quantum information](../README.md) · [All papers](../../../catalog/index.md)

# Sharp Schatten norms and extremizers of heterogeneous bosonic Gaussian channel products

Felix Dongting Fei · December 17, 2026

**Concurrent work.** [Yonglong Li, arXiv:2612.28990v1](https://arxiv.org/abs/2612.28990v1), Theorem 2, implies the ordinary identical-channel norm formula by setting the environment exponent to one and freezing its input at the vacuum, with output displacement noise as appropriate. His Corollary 3 treats positive maximizing triples under positive noise and interior orders. The additional scope investigated here is arbitrary heterogeneous gains/noises and classification of general operator extremizers, including identity spectators; this is not a claim of priority for identical-channel norms or coupled phase-sensitive channels. The original PDF was publicly available by December 18, 2026, 00:39:57 UTC ([fixed version](https://github.com/felixfei-research/Research/blob/735eca52d3fca7bf2aca922e17e0525fa29aa1f5/physics/quantum-information/thermal-gaussian-schatten-norms/proof.pdf)); Li’s submission date is December 17, and the exact public release hour is not verified. The remaining heterogeneous/equality scope requires independent mathematical review before further release.

[**Paper**](proof.pdf) · [LaTeX](proof.tex) · [Proof](proof.md) · [BibTeX](citation.bib)

For a finite product of one-mode phase-insensitive bosonic Gaussian channels with positive finite gains and finite noise, the ordinary Schatten p-to-q norm for 1 < p < q < ∞ equals the product of the thermal one-mode maxima, even for correlated or nonpositive inputs. Nonzero extremizers on active modes are scalar multiples of displaced products of the maximizing thermal states. With a noiseless spectator, the corresponding factor is a rank-one dyad. The paper treats endpoint and zero-gain cases separately.

The theorem concerns product channels, not coupled multimode channels. The norm proof uses the [joint relative-entropy inequality of Gao and Adesso](https://arxiv.org/html/2611.22915v1), Proposition 2, with its required strict quadratic comparison. The equality proof includes the monitored argument in the same manuscript.

[Lean: zero-gain thermal replacer (§7)](lean-zero-gain-replacer/) for finite exponents and diagonal thermal witnesses, including the ordered mixed case with zero first gain. This does not prove a reordering theorem or a positive-gain result.

<!-- proof packages -->

## Lean

- [Negative-half-axis coefficient monotonicity](lean/README.md)
- [Unique active-mode thermal maximizers](lean-active-thermal-optimizers/README.md)
- [Zero-gain thermal replacers have unbounded Schatten norm](lean-zero-gain-replacer/README.md)

<!-- /proof packages -->
