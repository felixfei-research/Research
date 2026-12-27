# Physical Strong Scott comparison with derived Thomas–Fermi variational Euler equation

This source-only supplement extends the [Thomas–Fermi minimization comparison](../lean-ivrii-tf-minimizer-comparison/README.md) of the [paper](../pointwise-strong-scott-coulomb-core.pdf). The manuscript and prior packages are unchanged.

This supplement derives the Thomas–Fermi Euler–Weyl equation from the literal Coulomb energy at the physical kinetic normalization and the fixed-mass minimizing property. It proves symmetric Coulomb cross integrability, the exact Hartree affine expansion, differentiation of the actual kinetic and full energy integrals, the constrained Euler inequalities and almost-everywhere complementarity. The canonical pointwise Euler–Weyl representative preserves the mass, energy and minimizing property, and the outer density comparison is invariant under this change. The theorem actual_ground_scott_from_ivrii_tf_variational gives the relative growing-core bound and strict positivity when the relative error is below one. No Euler relation or chemical potential is an input. Remaining inputs are an actual nonnegative measurable integrable L5/3 Thomas–Fermi fixed-mass minimizer of comparable mass, cited Ivrii inner and outer physical comparisons and their applicability, an actual hydrogen spectral eigenfamily with pointwise HasSum, classical two-sided profile and tail, and the actual ground eigenvector and Rayleigh minimum. This does not formalize existence of the Thomas–Fermi minimizer, the cited Ivrii estimates or hydrogen spectral/profile construction, or prove unconditional molecular density positivity.

## Replay

259 modules: 8 new and 251 exact shared sources. 612 distinct explicit declaration audits, 29 new. Use Python 3, Git, Lean 4.24.0 and pinned Mathlib revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7:

```sh
python3 replay.py --preflight
lake exe cache get
python3 replay.py
```

The runner checks source order, fingerprints, pinned package source revisions, and the standard Lean axiom inventory. The optional preflight checks the exact project input inventory and import order, without compilation. The 8 extension modules were freshly replayed in a separate workspace against the independently verified 251-module base; all 16 new Lean object/interface artifacts matched the development build exactly. The prior base and 5266 dependency artifacts were rechecked unchanged. Independent review verified the source scope and artifact integrity, not a second fresh full compilation.

[SHA256SUMS](SHA256SUMS) pins inputs; [audited-declarations.tsv](audited-declarations.tsv) records all 612 named audits. [verification.json](verification.json) records scope and replay details.
