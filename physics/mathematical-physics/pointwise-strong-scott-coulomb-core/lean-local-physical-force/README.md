# Physical local tagged H² estimate and both nonnegative cross pairings

This source-only supplement extends [the projected tagged equation package](../lean-projected-tagged-equation/README.md) for the [paper](../pointwise-strong-scott-coulomb-core.pdf). Prior packages and manuscript are unchanged.

The actual scaled fermionic ground eigenstate, with the original Rayleigh lower bound and nonnegative nuclear charges, gives the genuine uncut force graph with positive nuclear right-hand side and nonnegative ionic and literal Coulomb repulsion pairings. The analytic local cutoff graph yields the three derivative limits, actual cutoff equation and mass-weighted force bound. Its graph approximation lies in the true closed self-adjoint tag operator domain. Scalar tag cutoff preserves the positive shifted ionic graph; actual positive bounded Yosida approximations and Fourier commutation give the nonnegative kinetic/ionic cross pairing. Literal spin selection preserves the full physical H² graph and its exact curried ionic embedding. Smooth compact full physical functions yield literal product cutoff and tag-Laplacian graph limits; Fubini and the literal Coulomb field yield product L² membership, without assuming a separate product graph or nonnegative cross term. Regularization of the singular repulsion and uniqueness of the actual coefficient graph identify the nonnegative kinetic/repulsion cross pairing. Both actual signs combine with the force bound to produce the local tagged H² Laplacian square-integral estimate controlled by actual scaled local mass and the explicit nuclear and cutoff constants. The theorem retains fixed geometric cutoff hypotheses and the nuclear total-charge or uniform local bound, and does not yet construct these cutoffs. Physical density scaling and normalization, raw Ivrii/Thomas–Fermi B4 and model-density inputs, and the final comparison remain outside this verification. This is not the full unconditional Strong Scott theorem.

## Replay

188 modules: 33 new and 155 byte-identical shared sources. 447 distinct explicit declaration audits, 41 new. Use Python 3, Git, Lean 4.24.0 and pinned Mathlib revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7:

```sh
lake exe cache get
python3 replay.py
```

The runner checks exact source order, fingerprints, package revisions and 137 toolchain modules. It constructs fresh project objects in an isolated temporary workspace and rebuilds sixteen pinned dependency sources, plus missing cache objects if needed. Default per-process memory limit: 6144 MB.

[SHA256SUMS](SHA256SUMS) pins inputs; [audited-declarations.tsv](audited-declarations.tsv) records all 447 audits with only the standard Lean axioms. [verification.json](verification.json) records scope and replay counts.
