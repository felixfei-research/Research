# Projected physical Bochner tagged equation and exact Coulomb fibre terms

This source-only supplement extends [the ionic and Bochner kinetic graph package](../lean-ionic-bochner-graph/README.md) for the [paper](../pointwise-strong-scott-coulomb-core.pdf). Prior packages and manuscript are unchanged.

An actual physical fermionic eigenvector gives the four-term scaled ambient Bochner L² equation, with actual tag negative-Laplacian graph. Bounded spin extraction and the projection onto the true ionic fermionic Hilbert space give the actual projected four-term L² equation on the genuine tag kinetic domain of that space. Almost everywhere the projected curried field and its offset field form a pair in the actual shifted ionic operator graph, without any projection loss. Product-space physical nuclear and repulsive terms have their exact almost-everywhere identities under the coordinate unitary. The curried nuclear term is multiplication by the tag-only physical scalar potential; the spin-resolved curried repulsion is literal Coulomb multiplication almost everywhere, with spectator-exchange invariance ensuring that the projection does not alter it. Every actual free tag H² vector has the exact analytic graph approximation required for local Caccioppoli and cutoff estimates. The full local cutoff, force/repulsion estimates, density scaling and normalization, raw Ivrii/Thomas–Fermi B4 and model-density inputs remain outside this verification. This is not the full unconditional Strong Scott theorem.

## Replay

155 modules: 16 new and 139 byte-identical shared sources. 406 distinct explicit declaration audits, 21 new. Use Python 3, Git, Lean 4.24.0 and pinned Mathlib revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7:

```sh
lake exe cache get
python3 replay.py
```

The runner checks exact source order, fingerprints, package revisions and 137 toolchain modules. It constructs fresh project objects in an isolated temporary workspace and rebuilds sixteen pinned dependency sources, plus missing cache objects if needed. Default per-process memory limit: 6144 MB.

[SHA256SUMS](SHA256SUMS) pins inputs; [audited-declarations.tsv](audited-declarations.tsv) records all 406 audits with only the standard Lean axioms. [verification.json](verification.json) records scope and replay counts.
