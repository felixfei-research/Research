# Actual free kinetic, finite Coulomb operator and positive spectator graph

This source-only supplement extends [the direct raw-data Strong Scott comparison](../lean-direct-raw-core/README.md) for the [paper](../pointwise-strong-scott-coulomb-core.pdf). Prior packages and manuscript are unchanged.

Constructs the actual Fourier unitary on finite-dimensional Euclidean L² with Hilbert-valued fields, and the nonnegative self-adjoint free kinetic operator on its exact weighted Fourier H² domain. The finite signed Coulomb operator uses the proved moving-center Hardy graph bounds and a proved relative-perturbation self-adjointness theorem, without assuming Kato–Rellich. From the explicit ionic lower bound, the scaled offset is positive self-adjoint, and bounded positive graph approximations are constructed by the actual resolvent/Yosida argument; these feed the prior growing-core relative estimate and eventual positivity. External inputs remain the physical coordinate isometries and smooth compact component derivative graphs with component kinetic bound, antisymmetric reducing sector and ionic energy lower bound, the scaled tagged PDE graph and product/slice identities, physical cutoffs and raw Ivrii/Thomas–Fermi estimates, model and continuous density identification. No complete unconditional physical Hamiltonian construction or entire Strong Scott paper is asserted.

The actual Fourier integral yields Plancherel and its surjective L² extension, not a postulated unitary. The maximal nonnegative multiplier is proved self-adjoint, as is its unitary pullback. For the Fourier weight 4π²‖k‖², this gives the exact free kinetic operator and Fourier-domain graph. The finite signed Coulomb operator is self-adjoint on that domain using the coordinate Hardy graph witnesses and the proved relative-bound argument. Given the ionic lower bound, the scaled ionic offset is positive self-adjoint, and the earlier tagged force estimate is reached without assuming bounded positive approximants.

## Replay

70 modules: 17 new and 53 byte-identical shared sources. 173 distinct explicit audits, 45 new. Use Python 3, Git, Lean 4.24.0 and pinned Mathlib revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7:

```sh
lake exe cache get
python3 replay.py
```

The runner checks exact source order, fingerprints, package revisions and 137 toolchain modules. It constructs fresh project objects in an isolated temporary workspace and rebuilds nine pinned dependency sources. Default per-process memory limit: 6144 MB.

[SHA256SUMS](SHA256SUMS) pins inputs; [audited-declarations.tsv](audited-declarations.tsv) records all 173 audits with only standard Lean axioms. [verification.json](verification.json) records scope and replay counts.
