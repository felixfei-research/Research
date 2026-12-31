[Research](../../../README.md) / [Mathematical physics](../README.md) · [All papers](../../../catalog/index.md)

# Annular counterexamples to Baur’s magnetic Dirichlet eigenvalue conjecture

Felix Dongting Fei · 2026-12-20

[**Paper**](manuscript.pdf) · [alphaXiv v3](https://www.alphaxiv.org/abs/2612.annular-magnetic-eigenvalue-counterexamplesv3.pdf) · [LaTeX](manuscript.tex) · [BibTeX](citation.bib)

For each integer n ≥ 3 and each fixed B ≥ 2πn, a unit-area annulus with sufficiently small central hole has strictly smaller nth magnetic Dirichlet eigenvalue than the disk. This refutes the bounded-open formulation of [Baur’s Conjecture 4.2](https://arxiv.org/abs/2412.06533v2), not the simply connected version. See also Jin's contemporaneous [affirmative simply connected preprint](https://github.com/MColbrook/AIM/pull/245), which received an AIM AI proof audit and explicitly concerns the narrower topological class. The result does not address n = 2, identify an optimizer, or give a uniform hole threshold.

**Citation:** Felix Dongting Fei, “Annular counterexamples to Baur’s magnetic Dirichlet eigenvalue conjecture on bounded open sets,” 2026.

[Lean verification: explicit annular witness](lean/).

A different boundary condition gives a [sharp disk inequality for simply connected domains](../simply-connected-quantum-dot-faber-krahn/README.md).

<!-- proof packages -->

## Lean

The [complete original theorem](lean-full-paper/README.md) proves the actual physical magnetic Dirichlet Friedrichs operator, compact resolvent, counted eigenvalues, strict all-n and explicit Baur counterexamples (69 new verified native modules /225 audit events; 46 exact earlier dependency sources newly public without new credit).

- [The explicit physical annular trial quotients](lean/README.md)
- [Complete original Baur magnetic Dirichlet annulus counterexample](lean-full-paper/README.md)

<!-- /proof packages -->
