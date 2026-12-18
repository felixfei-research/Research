# Circumradius and Dirichlet eigenfunctions for the largest-Hessian operator

Felix Dongting Fei · 17 December 2026

For a bounded convex domain with circumradius $R$, the generalized principal eigenvalue is $\pi^2/(4R^2)$. The formula resolves the three minimization conjectures of Parini, Rossi, and Salort. A positive continuous eigenfunction with zero boundary data exists at that value exactly when the enclosing-ball center is interior.

[Paper (PDF)](proof.pdf) · [LaTeX source](proof.tex) · [Markdown proof](proof.md) · [BibTeX](citation.bib)

[Lean proof of Theorem 1](lean-circumradius-formula/): the positive lower-semicontinuous viscosity eigenvalue for the largest Hessian eigenvalue equals π²/(4R²), where R is the circumradius. This supplement does not address Theorem 2 or shape optimizers.

[Lean proof of the sharp fixed-diameter minimum](lean-circumradius-diameter-minimum/) gives regular-simplex equality and attainment. [Lean proof of the sharp planar fixed-perimeter infimum](lean-circumradius-perimeter/) uses the Cauchy-width integral and gives nonattainment and an explicit shrinking rectangle family. [Lean proof of planar Reuleaux attainment and uniqueness](lean-circumradius-reuleaux/) covers the constant-width class only. [Lean proof of the translated Hausdorff-limit clause](lean-circumradius-hausdorff/) shows that any given nonempty compact limit is a segment of length P/2.
