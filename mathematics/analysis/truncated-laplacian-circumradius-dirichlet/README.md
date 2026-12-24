[Research](../../../README.md) / [Analysis](../README.md) · [All papers](../../../catalog/index.md)

# Exact principal eigenvalue of the largest-Hessian operator on convex domains

Felix Dongting Fei · 17 December 2026

[**Paper**](proof.pdf) · [LaTeX](proof.tex) · [Proof](proof.md) · [BibTeX](citation.bib)

For a bounded convex domain with circumradius $R$, the generalized principal eigenvalue is $\pi^2/(4R^2)$. The formula resolves the three minimization conjectures of Parini, Rossi, and Salort. A positive continuous eigenfunction with zero boundary data exists at that value exactly when the enclosing-ball center is interior.

[Lean proof of Theorem 1](lean-circumradius-formula/): the positive lower-semicontinuous viscosity eigenvalue for the largest Hessian eigenvalue equals π²/(4R²), where R is the circumradius. This supplement does not address Theorem 2 or shape optimizers.

[Lean proof of the sharp fixed-diameter minimum](lean-circumradius-diameter-minimum/) gives regular-simplex equality and attainment. [Lean proof of the sharp planar fixed-perimeter infimum](lean-circumradius-perimeter/) uses the Cauchy-width integral and gives nonattainment and an explicit shrinking rectangle family. [Lean proof of planar Reuleaux attainment and uniqueness](lean-circumradius-reuleaux/) covers the constant-width class only. [Lean proof of the translated Hausdorff-limit clause](lean-circumradius-hausdorff/) shows that any given nonempty compact limit is a segment of length P/2.

<!-- proof packages -->

## Lean

<details>
<summary>11 proof packages</summary>

- [The balanced contact-ray obstruction](lean/README.md)
- [Boundary-center obstruction at the critical value](lean-boundary-center/README.md)
- [Sharp diameter minimum and regular-simplex equality](lean-circumradius-diameter-minimum/README.md)
- [Necessity in the critical Dirichlet characterization](lean-circumradius-dirichlet-necessity/README.md)
- [Critical Dirichlet eigenfunctions of the largest-Hessian operator](lean-circumradius-dirichlet-sufficiency/README.md)
- [The eigenvalue equals the circumradius formula](lean-circumradius-formula/README.md)
- [Hausdorff limits of fixed-perimeter minimizing sequences](lean-circumradius-hausdorff/README.md)
- [Sharp fixed-perimeter infimum and nonattainment](lean-circumradius-perimeter/README.md)
- [The planar Reuleaux diameter minimizer](lean-circumradius-reuleaux/README.md)
- [Fixed-diameter minimum of the largest-Hessian principal eigenvalue](lean-fixed-diameter/README.md)
- [Generalized principal eigenvalue for the largest-Hessian operator](lean-viscosity-circumradius/README.md)

</details>

<!-- /proof packages -->
