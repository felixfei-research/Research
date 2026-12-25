[Research](../../../README.md) / [Mathematical physics](../README.md) · [All papers](../../../catalog/index.md)

# Caflisch–Luke variance growth in scalar conductor and periodic Stokes models

Felix Dongting Fei · December 17, 2026 (revised December 24, 2026)

[**Paper**](proof.pdf) · [LaTeX](proof.tex) · [Proof](proof.md) · [BibTeX](citation.bib)

[Caflisch and Luke (1985)](https://doi.org/10.1063/1.865095) predicted that the velocity variance of sedimenting particles diverges as the suspension grows. For periodic Stokes flow, [Duerinckx and Gloria](https://arxiv.org/html/2004.03240) proved upper bounds and [identified the remaining lower-bound problem](https://arxiv.org/pdf/2607.09995#page=75).

**Periodic Stokes flow.** For a typical particle in a box of side $L$, the velocity variance along gravity grows at least as $L$ in three dimensions and $\log L$ in four. The estimates hold for finite-time sequential hard-core placement with a fixed positive gap and for Matérn type I thinning. They match the upper orders under the earlier mixing hypotheses, in particular for Matérn type I.

**Scalar conductor model.** For the infinite stationary floating-conductor problem with exterior mass regularization, finite-time sequential hard-core placement and sufficiently large fixed separation, the variance has order $\sqrt{T}$ in three dimensions and $\log T$ in four. These bounds match [Gloria’s upper estimates](https://arxiv.org/abs/1907.08182).

<!-- proof packages -->

## Lean

- [Finite Frobenius probe amplification](lean/README.md)
- [Periodic Stokes Palm variance: the three- and four-dimensional lower bounds](lean-periodic-stokes-palm-rates/README.md)
- [Sharp scalar-conductor Palm variance growth](lean-scalar-conductor-palm-rates/README.md)

<!-- /proof packages -->
