[Research](../../../README.md) / [Quantum information](../README.md) · [All papers](../../../catalog/index.md)

# Equality of projective and POVM steering thresholds for high-dimensional isotropic states

Felix Dongting Fei · December 17, 2026

For isotropic states in every sufficiently large finite dimension, arbitrary positive operator-valued measurements and projective measurements have exactly the same steering threshold. In the white-noise parametrization the critical visibility is

$$
\eta_c=\frac{H_d-1}{d-1},\qquad H_d=\sum_{k=1}^d\frac1k.
$$

[Kotowski and Oszmaniec](https://arxiv.org/pdf/2501.09339#page=8) obtained the logarithmic order and asked whether the constant loss could be removed. A comparison of volume-sampled Gaussian maxima gives equality in each sufficiently large dimension, including for standard Borel outcome spaces. The proof gives no effective dimension cutoff.

- Projective and All-POVM Isotropic Quantum Steering Thresholds Coincide in Sufficiently Large Dimensions: [**Paper**](isotropic-steering.pdf) · [alphaXiv v1](https://www.alphaxiv.org/abs/2612.isotropic-quantum-steering-thresholdsv1.pdf) · [LaTeX](isotropic-steering.tex) · [Cite](citation.bib)
- A Relative Comparison for Volume-Sampled Gaussian Maxima in Isotropic Quantum Steering: [**Paper**](gaussian-maxima.pdf) · [LaTeX](gaussian-maxima.tex) · [Cite](citation.bib)

## Zenodo

- [Projective and All-POVM Isotropic Quantum Steering Thresholds Coincide in Sufficiently Large Dimensions](https://doi.org/10.5281/zenodo.25312903) (includes the companion PDF)

<!-- proof packages -->

## Lean

These arguments cover finite support, extension to Borel outcomes and a two-column estimate in the companion paper.

- [Isotropic steering: projected two-column Gram penalty](lean/README.md)
- [Finite Haar-parent support criterion](lean-finite-parent-support/README.md)
- [Standard-Borel outcomes for isotropic steering](lean-standard-borel-outcomes/README.md)

<!-- /proof packages -->
