# Lean supplement: pure whole-space Coulomb continuity

This is the three-dimensional, complex spinless pure-state, whole-space restriction of Theorem 2 of [Strong lifting of spinless fermionic densities and continuity of the Levy–Lieb and Lieb functionals](https://github.com/felixfei-research/Research/tree/c925cc35c4daa146f5692ff10751a96f71c02ebb/physics/mathematical-physics/spinless-fermionic-density-lifting), by Felix Dongting Fei, for fixed N ≥ 2 and the actual repulsive pair potential 1/|x−y|.

For admissible densities with strong H¹ convergence of their square roots, the [endpoint](src/FermionicRecovery/LiteralWholeSpacePureCoulombContinuity.lean) proves continuity of the exact pure Levy–Lieb constrained search. It combines the previously proved lower bound on that same search with a new upper bound from exact-density fixed-state H¹ recovery and continuity of the actual kinetic-plus-Coulomb cost. No minimizer is assumed. The Coulomb potential belongs to the paper’s three-dimensional interaction class: its restriction to the unit ball is in L³ᐟ², and its complement is bounded. This supplement does not formalize the mixed functional, other interactions, arbitrary spin, Dirichlet domains, N = 1, or the whole paper.

## Replay

The independent replay rebuilt the four new modules from source over 131 previously independently rebuilt project dependencies. The [separate diagnostic](src/CoulombIndependentEndpointAudit.lean) printed only propext, Classical.choice, and Quot.sound for its three named declarations. The 131 carried-forward source files match the previously published fixed-state supplement. The standalone checker rebuilds all 135 project modules from source, then runs the diagnostic.

Use Python 3.9 or later, Git, the Lean 4.24.0 executable (compiler commit beginning 797c613e), and trusted ordinary Mathlib/package checkouts and built standard libraries according to DEPENDENCIES.tsv. The Mathlib checkout contains the other packages under .lake/packages. Provide an existing writable scratch parent outside source and dependency checkouts. The verifier neither installs dependencies nor writes into those checkouts. It checks external checkout roots and HEAD commits only, not working-tree contents, Git configuration, built object bytes, or binary provenance. It trusts caller-supplied prebuilt external Lean/Mathlib libraries; it never reuses prebuilt project objects.

```sh
sha256sum -c SHA256SUMS  # macOS: shasum -a 256 -c SHA256SUMS
python3 verify.py /path/to/lean /path/to/mathlib4 /tmp
```
