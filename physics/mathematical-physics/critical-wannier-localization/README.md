[Research](../../../README.md) / [Mathematical physics](../README.md) · [All papers](../../../catalog/index.md)

# Critical Wannier localization at full density and sparse topological obstructions

Felix Dongting Fei · December 17, 2026

[**Paper**](proof.pdf) · [LaTeX](proof.tex) · [Proof](proof.md) · [BibTeX](citation.bib)

[Rossi and Panati](https://arxiv.org/abs/2407.14235) related sufficiently strong algebraic localization to triviality in the ordinary Roe algebra. At positive lower occupation density, the uniform Roe algebra detects sparse obstructions that distinguish exponential localization from localization at the volume-critical scale.

For exponentially local projections, we characterize when topology supported at zero uniform density can be removed inside the occupied space. In three dimensions this yields a sparse-cut criterion. Explicit Chern stacks separate quadratic and cubic tail localization.

[Stack replay](wannier-stack-certificate.js): run `node wannier-stack-certificate.js`. It checks exact polynomial, sign, and finite-residue calculations for the stack examples. The analytic and all-scale arguments are in the paper.

[Lean: integer-layer packing equivalence (B(5))](lean-layer-packing/). This does not cover the geometric or topological conclusions, basis construction, or all of Part B.

[Lean: fixed-height spatial deletion and layer equivalence](lean-layer-packing/SPATIAL-LAYERS.md) on the six-neighbor ℤ³ graph for coordinate-aligned integer heights. This does not cover the topological or basis results.

<!-- proof packages -->

## Lean

<details>
<summary>6 proof packages</summary>

- [Finite substitution tiles for the Wannier stack](lean/README.md)
- [The layer-height packing and deletion criterion](lean-layer-packing/README.md)
- [General spatial sparse cuts and the restricted integer coboundary](lean-restricted-coboundary-sparse-cut/README.md)
- [Two zero-mean stack diagnostics](lean-stack-diagnostic/README.md)
- [Uniform cube density and Stone–Čech invariant support](lean-stone-cech-sparse-support/README.md)
- [Single occupied vacuum plane in ambient uniform Roe K-theory](lean-vacuum-plane/README.md)

</details>

<!-- /proof packages -->
