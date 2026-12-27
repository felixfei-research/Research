# Actual fermionic molecular Coulomb Hamiltonian and reducing sector

This source-only supplement extends [the Cartesian Coulomb operator package](../lean-cartesian-coulomb/README.md) for the [paper](../pointwise-strong-scott-coulomb-core.pdf). Prior packages and manuscript are unchanged.

The actual orthogonal coordinate pullback and arbitrary unitary spin-fiber action commute with the Fourier unitary and the true free kinetic graph on its exact weighted Fourier H² domain. The finite signed Cartesian Coulomb potential acts by its literal reciprocal-distance sum almost everywhere. The finite character average is an orthogonal projection; the actual restriction of a self-adjoint graph commuting with the action is self-adjoint on the intersection domain. For arbitrary finite electron count and spin multiplicity the simultaneous electron coordinate and spin-label permutation actions and permutation sign are constructed, together with each Cartesian tag and its measurable different-electron spectator center. The actual molecular Hamiltonian with kinetic −Δ, nuclear attraction and electron-pair Coulomb repulsion commutes with the simultaneous exchanges; its actual fermionic restriction is self-adjoint on the exact antisymmetric intersection domain. The ionic escape inequality and physical scaled offset, scaled tagged PDE and the product/slice graph identifications for physical eigenvectors, and raw Ivrii/Thomas–Fermi B4, model and density inputs remain external. This is not the entire unconditional Strong Scott theorem.

The group average is proved symmetric, idempotent and onto its character sector. The adjoint relation for the restricted graph extends to the ambient graph via this orthogonal average. The molecular scalar potential is proven invariant under arbitrary physical electron exchanges; the domain and operator therefore reduce to the fermionic subspace with the actual spin-label action.

## Replay

97 modules: 8 new and 89 byte-identical shared sources. 268 distinct explicit declaration audits, 32 new. Use Python 3, Git, Lean 4.24.0 and pinned Mathlib revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7:

```sh
lake exe cache get
python3 replay.py
```

The runner checks exact source order, fingerprints, package revisions and 137 toolchain modules. It constructs fresh project objects in an isolated temporary workspace and rebuilds sixteen pinned dependency sources, plus missing cache objects if needed. Default per-process memory limit: 6144 MB.

[SHA256SUMS](SHA256SUMS) pins inputs; [audited-declarations.tsv](audited-declarations.tsv) records all 268 audits with only the standard Lean axioms. [verification.json](verification.json) records scope and replay counts.
