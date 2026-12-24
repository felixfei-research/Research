[Research](../../../README.md) / [Mathematical physics](../README.md) · [All papers](../../../catalog/index.md)

# Continuity of the pure and mixed ground-state Levy–Lieb and Lieb functionals

Felix Dongting Fei

**Relation to the finite-spin lifting paper.** The stronger jointly continuous lifting in [Lifting a Prescribed One-Particle Density through an Arbitrary Fermionic Wave Function](https://github.com/felixfei-research/Research/blob/381235fe98705423dae0817f4eca523f3e751596/mathematics/analysis/lieb-density-openness/lieb-density-openness.pdf) includes the spinless setting. The sequential spinless lifting here is an overlapping related result and is not counted as an independent duplicate solution. The companion contribution is Garrigue’s ground-state functional continuity conjecture in the stated pure/mixed finite-energy classes. The stronger lift also supplies mixed recovery with a fixed ℓ² fiber. [Bindini, Theorem 5.1.2](https://ricerca.sns.it/bitstream/11384/104289/1/BINDINI_Tesi_PhD_corretta.pdf) established conditional pure continuity; [Lammert](https://arxiv.org/abs/1402.1381v2) established the corresponding lower semicontinuity and whole-space Coulomb compactness methods. This is counted as a companion, not a separate lifting breakthrough. The original exact spinless manuscript was publicly available by December 20, 2026, 00:10:07 UTC ([fixed version](https://github.com/felixfei-research/Research/blob/01e0bca39d31844f44e61762a6e593831f9910a0/physics/mathematical-physics/spinless-fermionic-density-lifting/spinless-fermionic-density-lifting.pdf)).

[**Paper**](spinless-fermionic-density-lifting.pdf) · [LaTeX](spinless-fermionic-density-lifting.tex) · [BibTeX](citation.bib)

The manuscript proves exact H¹ lifting of scalar densities for spinless fermions with N ≥ 2 at fixed ancillary fibers. It derives finite-energy continuity of the pure and mixed ground-state (k = 0) Levy–Lieb and Lieb functionals in the original interaction, exponent and dimension classes, on the whole space and for H¹₀ Dirichlet states. For N = 1 it uses the von Weizsäcker identity only. It does not address arbitrary spin, all of Lieb’s Question 2, L¹ density, exact Kohn–Sham v-representability, or excited states.

<a name="formalization"></a>
<details>
<summary>Scope of individual Lean arguments</summary>

[Lean supplement: localized reservoir](lean-localized-reservoir/) formalizes only the real whole-space construction in §2: density, norm, support, weak H¹ derivatives, and kinetic energy. It does not formalize the strong lift, Dirichlet case, or continuity theorem.

[Lean supplement: pure whole-space lower semicontinuity](lean-pure-whole-space-liminf/) proves the lower direction of the literal pure Levy–Lieb search for complex spinless states with strong density-root L² convergence and an actual nonnegative measurable pair interaction. It does not cover upper recovery, mixed states, Dirichlet domains, or the whole paper.

[Lean supplement: pure fixed-state whole-space lifting](lean-fixed-state-whole-space-pure-lift/) formalizes the scalar-complex, spinless whole-space restriction of Theorem 1 (D ≥ 1, N ≥ 2). It gives exact marginal densities and strong H¹ convergence to the same fixed state. This is not Dirichlet or mixed-state lifting, interaction-energy continuity, or a formalization of the whole paper. [Download the checked source package](lean-fixed-state-whole-space-pure-lift/garrigue-fixed-state-whole-space-pure-lift-v1.tar.gz).

[Lean supplement: pure whole-space Coulomb continuity](lean-pure-whole-space-coulomb-continuity/) formalizes the three-dimensional, complex spinless pure-state restriction of Theorem 2 for N ≥ 2 with the actual repulsive pair Coulomb interaction. It proves continuity of the pure constrained search under strong H¹ convergence of density roots, not mixed-state, Dirichlet or general-interaction continuity. [Download the checked source package](lean-pure-whole-space-coulomb-continuity/lean-pure-whole-space-coulomb-continuity-v1.tar.gz).

</details>

## Citation

Felix Dongting Fei. “Strong lifting of spinless fermionic densities and continuity of the Levy–Lieb and Lieb functionals.” Research manuscript, manuscript dated 2026-12-19; exact public version verified by 2026-12-20 UTC. [Public record](https://github.com/felixfei-research/Research/tree/main/physics/mathematical-physics/spinless-fermionic-density-lifting).

The [finite-spin theorem](../../../mathematics/analysis/lieb-density-openness/README.md) gives the joint lift through an arbitrary starting state.

<!-- proof packages -->

## Lean

<details>
<summary>4 proof packages</summary>

- [Lean supplement: pure fixed-state lifting on the whole space](lean-fixed-state-whole-space-pure-lift/README.md)
- [The localized pure fermionic reservoir in Lean](lean-localized-reservoir/README.md)
- [Lean supplement: pure whole-space Coulomb continuity](lean-pure-whole-space-coulomb-continuity/README.md)
- [Pure whole-space Levy–Lieb lower semicontinuity](lean-pure-whole-space-liminf/README.md)

</details>

<!-- /proof packages -->
