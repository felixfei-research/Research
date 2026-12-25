[Research](../../../README.md) / [Probability and stochastic analysis](../README.md) · [All papers](../../../catalog/index.md)

# Fixed-shape Fisher–Hartwig fusion and negative-power Gaussian chaos in the spherical ensemble

Felix Dongting Fei · 17 December 2026 (clarified December 24, 2026)

[**Paper**](proof.pdf) · [LaTeX](proof.tex) · [Proof](proof.md) · [BibTeX](citation.bib)

For the spherical ensemble, a finite-matrix estimate on close pairs establishes convergence to normalized negative-power Gaussian multiplicative chaos throughout the range $1\le\gamma\lt2$ left open in [Keleş–Lambert, Remark 1.5](https://arxiv.org/abs/2612.26791v1).

For a fixed cluster shape with individually integrable attractive singularities, a regularized determinant describes fusion uniformly from arbitrarily small separations to mesoscopic scales. The proof uses the separated asymptotics and one-charge constants of Keleş and Lambert.

[Lean: exact finite spherical cap quotient (Eq. 5)](lean-finite-cap-quotient/) verifies the normalized chart moment quotient and its determinant forms for distinct microscopic locations and individual charges in [0,2). This does not establish Eq. (4), asymptotic fusion, or chaos.

[Lean proof of critical divergence at the chart center](lean-finite-cap-quotient/CRITICAL-CHARGE.md): for each N ≥ 1, the normalized single-charge expectation at the center is infinite for γ ≥ 2. This supplement does not formalize rotations to other positions or chaos limits.

The determinant compression is an integrated form; [Chafaï–García-Zelada–Xu](https://arxiv.org/abs/2606.00330v1) §1.9 formulates the opposite, repulsive-sign chaos question.

<!-- proof packages -->

## Lean

<details>
<summary>4 proof packages</summary>

- [Spherical Fisher–Hartwig finite charge reindexing](lean/README.md)
- [Spherical Fisher–Hartwig: absolute cap normalization in equation (6)](lean-cap-normalization/README.md)
- [Exact finite spherical Fisher–Hartwig cap quotient](lean-finite-cap-quotient/README.md)
- [Spherical Fisher–Hartwig asymptotics at growing separation](lean-mesoscopic-matching/README.md)

</details>

<!-- /proof packages -->
