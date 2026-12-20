# Lean supplement: pure fixed-state lifting on the whole space

This supplement formalizes the complex spinless pure-state, whole-space, D ≥ 1 and N ≥ 2 restriction of Theorem 1 of [Strong lifting of spinless fermionic densities and continuity of the Levy–Lieb and Lieb functionals](https://github.com/felixfei-research/Research/tree/eeb2e9a1f6669b3e620482ac31c7d066d943468a/physics/mathematical-physics/spinless-fermionic-density-lifting), by Felix Dongting Fei.

For a specified normalized antisymmetric state with its weak first derivatives, a sequence of admissible nonnegative density roots converging strongly in H¹ has a corresponding sequence of normalized antisymmetric states with the exact physical first-marginal densities, converging strongly in H¹ to that same specified state. See [the exact theorem](src/FermionicRecovery/LiteralWholeSpaceFixedStatePureLift.lean) and [the declaration audit](src/FixedStateIndependentAudit.lean). The supplement does not formalize the Dirichlet or mixed-state cases, arbitrary spin, Lᵖ or interaction-energy continuity, a Coulomb application, or the whole paper. [SCOPE.json](SCOPE.json) is a scope summary, not an executable proof.

## Replay

The source package contains 131 dependency-ordered project modules and one separate diagnostic. The independent check rebuilt the 56 new modules from source over 75 previously independently rebuilt project dependencies; the final audit printed only propext, Classical.choice, and Quot.sound for its five named declarations. The 75 carried-forward sources are an exact byte match to their manifests in the previously published localized-reservoir and pure whole-space liminf supplements; the upstream provider notices and license are retained. This standalone replay instead rebuilds all 131 project modules from source.

Use Python 3.9 or later, Git, the Lean 4.24.0 executable (compiler commit beginning 797c613e), and trusted ordinary Mathlib/package checkouts and built standard libraries according to DEPENDENCIES.tsv. The Mathlib checkout contains the other packages under .lake/packages. Provide an existing writable scratch parent outside source and dependency checkouts. The verifier neither installs dependencies nor writes into those checkouts. It checks external checkout roots and HEAD commits only, not working-tree contents, Git configuration, built object bytes, or binary provenance. It trusts caller-supplied prebuilt external Lean/Mathlib libraries; it never reuses prebuilt project objects.

```sh
sha256sum -c SHA256SUMS  # macOS: shasum -a 256 -c SHA256SUMS
python3 verify.py /path/to/lean /path/to/mathlib4 /tmp
```
