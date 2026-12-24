[Research](../../../README.md) / [Mathematical physics](../README.md) · [All papers](../../../catalog/index.md)

# Exact Poincaré exponent for 2D Wilson U(1) gauge theory

Felix Dongting Fei · 17 December 2026 (clarified December 24, 2026)

[**Paper**](proof.pdf) · [Proof](proof.md) · [LaTeX](proof.tex) · [BibTeX](citation.bib)

The gauge-invariant Poincaré constant for the two-dimensional periodic Wilson U(1) law has exact logarithmic exponent 2 along every sequence with $L^2/\beta$ tending to a finite positive limit. This does not assert a volume-uniform estimate, polynomial prefactor or continuum mass gap.

Lean proves the [original edge Poincaré upper bound](lean-edge-poincare/) and the [full gauge-invariant Arrhenius theorem](lean-edge-poincare/ARRHENIUS.md): for the optimal smooth gauge-invariant constant of the original compact edge Gibbs law, log C/β tends to 2 when L²/β tends to a positive finite constant. The proof does not establish a sharp polynomial lower prefactor or a dynamics result.

Earlier [Eriksson A Corollary 1.4 / Eq. (36)](https://airr.science/papers/ARR-2026-2N1M46ZTAB8CP9D1/versions/v1/) already gives the parity cutoff and lower exponent, and [Eriksson B Thm. 1.5(i), Eq. (16) in deposited PDF](https://airr.science/papers/ARR-2026-7YF9V9MV4A87E8ZH/versions/v1/ARR-2026-7YF9V9MV4A87E8ZH-v1.pdf) extends the lower bound to all sizes above the cutoff. [Rothkopf §III.2](https://arxiv.org/html/2608.16451v1#S3.SS2) identifies the 2β action barrier. The incremental result is the matching fixed-area upper exponent and lower bound also at smaller areas.

<!-- proof packages -->

## Lean

- [The finite Wilson torus lift](lean/README.md)
- [Wilson U(1): Poincaré upper bound for the original edge Gibbs measure](lean-edge-poincare/README.md)

<!-- /proof packages -->
