[Research](../../../README.md) / [Geometry](../README.md) · [All papers](../../../catalog/index.md)

# Two thresholds for fractional Sobolev distance on the Virasoro–Bott circle group

Felix Dongting Fei

[**Paper**](proof.pdf) · [LaTeX](proof.tex) · [Proof](proof.md) · [BibTeX](citation.bib)

For the standard real-centered extension of the smooth orientation-preserving circle diffeomorphism group, the inhomogeneous right-invariant Sobolev distance vanishes for $0\le s\le1/2$, has exactly the center fibers at zero distance for $1/2<s<3/2$, and separates points for $s\ge3/2$. The intermediate distance is exactly the known base distance after projection.

The December 24, 2026 clarification credits [Nag, Eq. (52)](https://www.acadsci.fi/mathematica/Vol18/nag.pdf#page=16) for the related Fourier-matrix structure and [Shen–Tang, Theorems 1.2–1.3](https://arxiv.org/html/1801.10361v3) for the critical log-derivative flow framework. The new threshold concerns the Bott center; the proof applies to the standard cocycle and piecewise smooth paths, not Sobolev completions or geodesic completeness.

[Lean: subcritical central collapse in coordinates](lean-central-collapse/). For `0 ≤ s < 3/2`, the proof constructs piecewise-smooth horizontal loops with arbitrary signed central displacement and arbitrarily small Fourier length. It does not establish the global Bott metric or separation at the critical exponent.

[Lean: critical central separation](lean-critical-center/) proves a positive lower bound on the critical Fourier length for a prescribed nonzero central displacement, for the explicit piecewise periodic lift charts and stated regularity assumptions. It does not prove the full group-distance theorem.

[Lean proofs for piecewise C¹ coordinate paths](lean-subcritical-distance-equality/) and [jointly smooth coordinate paths](lean-subcritical-distance-equality/JOINTLY-SMOOTH.md) give the equality of base and lifted distance infima for 0 ≤ s < 3/2, and characterize zero distance by equality of base endpoints for 1/2 < s < 3/2. These are coordinate-path results, not an identification with an abstract diffeomorphism-group path class.

<!-- proof packages -->

## Lean

<details>
<summary>6 proof packages</summary>

- [Virasoro–Bott angular integral estimate](lean/README.md)
- [Short horizontal loops in the Virasoro–Bott center](lean-central-collapse/README.md)
- [Critical central separation on the Virasoro–Bott circle extension](lean-critical-center/README.md)
- [Intrinsic embedded-circle Virasoro–Bott distance](lean-intrinsic-circle-distance/README.md)
- [Critical point separation for intrinsic Virasoro–Bott distance](lean-intrinsic-critical-separation/README.md)
- [Virasoro–Bott and base distance equality for piecewise-C¹ lift coordinates](lean-subcritical-distance-equality/README.md)

</details>

<!-- /proof packages -->
