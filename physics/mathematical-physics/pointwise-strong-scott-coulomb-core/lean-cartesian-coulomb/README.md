# Actual smooth compact graph core and Cartesian Coulomb Hamiltonian

This source-only supplement extends [the free kinetic and Coulomb operator package](../lean-free-kinetic-coulomb/README.md) for the [paper](../pointwise-strong-scott-coulomb-core.pdf). Prior packages and manuscript are unchanged.

The actual Fourier H² graph has first and mixed second weak derivative rows, a smooth compact graph core and a converse distributional Laplacian characterization. For each selection of three Cartesian coordinates, the explicit measure-preserving splitting and its smooth compact slices construct a Coulomb coordinate graph without assuming coordinate-graph witnesses. The finite signed Cartesian Coulomb Hamiltonian with arbitrary finitely many selected coordinate triples and measurable spectator-dependent centers is self-adjoint on the exact full weighted Fourier H² domain, with literal reciprocal-distance terms almost everywhere and an infinitesimal relative bound. The construction covers fixed nuclear centers and spectator-coordinate-dependent pair centers by choosing the center functions. The explicit fermionic spin and antisymmetric reducing sector, the physical ionic lower spectral bound and scaled offset, the scaled tagged PDE and its physical eigenvector product/slice graph identifications, and raw Ivrii/Thomas–Fermi local estimates and model and density identifications remain external. This is not an unconditional proof of the entire Strong Scott theorem.

The inverse Fourier integral is differentiated in arbitrary complete complex Banach fields. Finite-band approximants are smooth to all orders and converge in each Cartesian component Laplacian graph. Dilated smooth compact cutoffs produce compact approximants; self-adjointness and graph-core convergence give the converse distributional characterization.

## Replay

89 modules: 19 new and 70 byte-identical shared sources. 236 distinct explicit declaration audits, 63 new. Use Python 3, Git, Lean 4.24.0 and pinned Mathlib revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7:

```sh
lake exe cache get
python3 replay.py
```

The runner checks exact source order, fingerprints, package revisions and 137 toolchain modules. It constructs fresh project objects in an isolated temporary workspace and rebuilds sixteen pinned dependency sources, plus missing cache objects if needed. Default per-process memory limit: 6144 MB.

[SHA256SUMS](SHA256SUMS) pins inputs; [audited-declarations.tsv](audited-declarations.tsv) records all 236 audits with only the standard Lean axioms. [verification.json](verification.json) records scope and replay counts.
