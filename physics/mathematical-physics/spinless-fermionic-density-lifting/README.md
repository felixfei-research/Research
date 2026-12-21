# Strong lifting of spinless fermionic densities and continuity of the Levy–Lieb and Lieb functionals

**Felix Dongting Fei**

The manuscript proves exact H¹ lifting of scalar densities for spinless fermions with N ≥ 2 at fixed ancillary fibers. It derives finite-energy continuity of the pure and mixed ground-state (k = 0) Levy–Lieb and Lieb functionals in the original interaction, exponent and dimension classes, on the whole space and for H¹₀ Dirichlet states. For N = 1 it uses the von Weizsäcker identity only. It does not address arbitrary spin, all of Lieb’s Question 2, L¹ density, exact Kohn–Sham v-representability, or excited states.

[Manuscript PDF](spinless-fermionic-density-lifting.pdf) · [LaTeX source](spinless-fermionic-density-lifting.tex) · [BibTeX](citation.bib)

[Lean supplement: localized reservoir](lean-localized-reservoir/) formalizes only the real whole-space construction in §2: density, norm, support, weak H¹ derivatives, and kinetic energy. It does not formalize the strong lift, Dirichlet case, or continuity theorem.

[Lean supplement: pure whole-space lower semicontinuity](lean-pure-whole-space-liminf/) proves the lower direction of the literal pure Levy–Lieb search for complex spinless states with strong density-root L² convergence and an actual nonnegative measurable pair interaction. It does not cover upper recovery, mixed states, Dirichlet domains, or the whole paper.

[Lean supplement: pure fixed-state whole-space lifting](lean-fixed-state-whole-space-pure-lift/) formalizes the scalar-complex, spinless whole-space restriction of Theorem 1 (D ≥ 1, N ≥ 2). It gives exact marginal densities and strong H¹ convergence to the same fixed state. This is not Dirichlet or mixed-state lifting, interaction-energy continuity, or a formalization of the whole paper. [Download the checked source package](lean-fixed-state-whole-space-pure-lift/garrigue-fixed-state-whole-space-pure-lift-v1.tar.gz).

[Lean supplement: pure whole-space Coulomb continuity](lean-pure-whole-space-coulomb-continuity/) formalizes the three-dimensional, complex spinless pure-state restriction of Theorem 2 for N ≥ 2 with the actual repulsive pair Coulomb interaction. It proves continuity of the pure constrained search under strong H¹ convergence of density roots, not mixed-state, Dirichlet or general-interaction continuity. [Download the checked source package](lean-pure-whole-space-coulomb-continuity/lean-pure-whole-space-coulomb-continuity-v1.tar.gz).

## Citation

Felix Dongting Fei. “Strong lifting of spinless fermionic densities and continuity of the Levy–Lieb and Lieb functionals.” Research manuscript, released 2026-12-19 UTC. [Public record](https://github.com/felixfei-research/Research/tree/main/physics/mathematical-physics/spinless-fermionic-density-lifting).
