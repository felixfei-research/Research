# Ionic escape comparison and positive fermionic Coulomb offset

This source-only supplement extends [the fermionic Coulomb operator package](../lean-fermionic-coulomb/README.md) for the [paper](../pointwise-strong-scott-coulomb-core.pdf). Prior packages and manuscript are unchanged.

The actual labeled and fermionic molecular Coulomb Hamiltonians have the verified H² domains. Every normalized actual antisymmetric ionic domain vector is approximated in Rayleigh energy by normalized smooth compactly supported antisymmetric vectors. Actual normalized compact smooth scalar orbitals have arbitrarily small free kinetic Rayleigh energy and vanish on arbitrarily large balls. The separated ionic-orbital product has exact mass, separated free kinetic energy, and exact signed Coulomb potential with remote repulsion bounded by the ionic electron count divided by separation. Permutations that fix the added electron act by the ionic sign; all other permutations have zero cross mass and true Hamiltonian cross energy. Its actual antisymmetric projection is nonzero, and the normalized projected Rayleigh energy equals that of the labeled product. Every normalized full-system Rayleigh lower bound therefore bounds every actual ionic normalized Rayleigh energy, and the entire ionic operator domain in quadratic energy. For nonnegative nuclear charges and an available spin label, the actual ionic fermionic Hamiltonian shifted by such a lower bound and positively scaled is positive self-adjoint, without assuming ionic energy order. The infima of the actual Rayleigh sets obey the ionic comparison (full-system set bounded below and ionic set nonempty). No strict binding or vacuum-ion theorem is claimed. The physical scaled tagged PDE and spectator graph identification for the full ground vector, product/slice graph, and raw Ivrii/Thomas–Fermi B4, model and density inputs remain external. This is not the full unconditional Strong Scott theorem.

The escape argument uses the actual compact-domain approximation, normalized distant orbital, and the exact projected molecular energy. The final comparison is for all normalized ionic domain trials, not just separated product trials; the positive offset is on the actual restricted self-adjoint ionic operator.

## Replay

116 modules: 19 new and 97 byte-identical shared sources. 326 distinct explicit declaration audits, 58 new. Use Python 3, Git, Lean 4.24.0 and pinned Mathlib revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7:

```sh
lake exe cache get
python3 replay.py
```

The runner checks exact source order, fingerprints, package revisions and 137 toolchain modules. It constructs fresh project objects in an isolated temporary workspace and rebuilds sixteen pinned dependency sources, plus missing cache objects if needed. Default per-process memory limit: 6144 MB.

[SHA256SUMS](SHA256SUMS) pins inputs; [audited-declarations.tsv](audited-declarations.tsv) records all 326 audits with only the standard Lean axioms. [verification.json](verification.json) records scope and replay counts.
