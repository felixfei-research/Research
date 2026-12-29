[Research](../../../README.md) / [Mathematical physics](../README.md) · [All papers](../../../catalog/index.md)

# The planar quantum dot Faber–Krahn inequality without topological restrictions

Felix Dongting Fei · 29 December 2026 (all-topology extension) · 17 December 2026 (simply connected predecessor)

[**Current paper**](full-topology-proof.pdf) · [LaTeX](full-topology-proof.tex) · [BibTeX](full-topology-citation.bib) · [Source and verification note](full-topology-verification.md)

We prove [Conjectures 1.3 and 1.1 of Duran, Mas and Sanz-Perela](https://arxiv.org/abs/2507.18698v2) in their full stated planar domain class. Among bounded connected planar domains with $C^2$ boundary and fixed area, the disk uniquely minimizes the first $\bar\partial$-Robin eigenvalue for every positive scalar parameter, with no simple-connectivity restriction. Their spectral correspondence gives the strict quantum-dot Dirac inequality for every nonnegative mass and every interior boundary angle, with equality only for disks up to translation. The result includes [the massless infinite-mass question posed at AIM in 2019](https://aimath.org/pastworkshops/shapesurfacerep.pdf), Problem 5.1.

The proof uses a weighted-perimeter minimization for a fixed complex trial function, a first variation with signed integer winding on every boundary component, and an area-penalized equality argument. It draws on the signed-winding/perimeter method of [Ammari and Qiu](https://arxiv.org/abs/2610.08665v2), whose theorem addresses smooth simply connected infinite-mass domains, and on the variational precedents of Bucur and Giacomini for the ordinary Robin Laplacian. The present mechanism removes the topology restriction without assuming a nonvanishing eigenspinor. Zigzag endpoint operators, unrestricted negative mass, and higher eigenvalues are not included.

## Earlier manuscript (17 December 2026)

[Paper](proof.pdf) · [LaTeX](proof.tex) · [Proof](proof.md) · [BibTeX](citation.bib) · [First publicly traceable PDF](https://github.com/felixfei-research/Research/blob/d9404640abf51dfe25d400eb816473e7ca9d348f/physics/mathematical-physics/simply-connected-quantum-dot-faber-krahn/proof.pdf)

The earlier result established the simply connected cases, using continuation of nonvanishing in the Robin parameter. Its first publicly traceable GitHub commit is from 17 December 2026, 15:33:47 UTC. This date applies to the earlier version, not the all-topology extension published on 29 December 2026. The earlier files and their history remain available.

In the [magnetic Dirichlet problem](../baur-magnetic-dirichlet-annulus-counterexample/README.md), annuli yield counterexamples to the disk inequality for higher eigenvalues at sufficiently large magnetic field.

## AI-use disclosure

AI systems were used for mathematical exploration, proof development, manuscript drafting, and independent internal proof checks. The selection and direction of the research were set by the author. These internal checks are not external peer review.

<!-- proof packages -->

## Lean

These five packages accompany the 17 December 2026 simply connected manuscript. They do not formalize the new weighted-perimeter and signed-winding proof on multiply connected domains; no Lean verification of the new all-topology theorem is claimed.

<details>
<summary>5 proof packages</summary>

- [Local ray-sign obstruction for a nonnegative stream](lean/README.md)
- [The scalar quantum-dot comparison on a (C^2) domain](lean-c2-scalar-comparison/README.md)
- [Strict scalar and Dirac Faber–Krahn comparison on C² domains](lean-c2-strict-scalar-dirac/README.md)
- [Nonvanishing continuation for the scalar quantum-dot problem](lean-scalar-nonvanishing/README.md)
- [Smooth-domain scalar Faber–Krahn comparison](lean-smooth-scalar-comparison/README.md)

</details>

<!-- /proof packages -->
