# Actual hydrogen model regularity and physical relative Strong Scott comparison

This source-only supplement extends [the physical density comparison package](../lean-physical-density-comparison/README.md) for the [paper](../pointwise-strong-scott-coulomb-core.pdf). Prior packages and manuscript are unchanged.

The actual literal one-center Coulomb Hamiltonian on the true Fourier H² domain is self-adjoint by singular Hardy and Kato–Rellich, with an exact physical eigen equation. Nonpositive-energy eigenstates (the formal condition permits zero) provide a local force graph with nonnegative scalar cross and uniform spectral density cell bounds without a many-particle ground minimum assumption. The countable eigen-density family has the local center and one-half Hölder estimates by finite positive sums and pointwise HasSum. Exact affine Hamiltonian and eigenvector conjugation, charge and energy scaling, continuous density scaling, and spin multiplicity two yield shifted and charge-scaled local model regularity. Given the classical two-sided pointwise hydrogen profile and an actual countable eigenfamily with pointwise HasSum, the inner model local mass, center lower and upper bounds and Holder estimates and the outer uniform model center and constant-model B4 mass are derived. RawScottB4Only contains the actual inner B4 L1 comparison to the varying hydrogen model and outer comparison to its frozen center, including the outer TF-to-hydrogen raw identification. The final theorem actual_ground_scott_hydrogen_relative_positive proves the physical relative growing-core comparison and positivity when the explicit error is below one, using constants chosen before geometry, charge fractions, particle counts and ground vector. The eigenfamily and HasSum, classical two-sided pointwise profile, raw B4 comparisons, physical ground vector and Rayleigh minimum remain external inputs. No complete orthonormal hydrogen spectral basis, classical Heilmann–Lieb profile theorem or asymptotics, Ivrii or TF estimates, or general molecular density positivity is formalized here. This is not an unconditional Strong Scott theorem.

## Replay

221 modules: 15 new and 206 byte-identical shared sources. 509 distinct explicit declaration audits, 29 new. Use Python 3, Git, Lean 4.24.0 and pinned Mathlib revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7:

```sh
lake exe cache get
python3 replay.py
```

The runner checks exact source order, fingerprints, package revisions and 137 toolchain modules. It constructs fresh project objects in an isolated temporary workspace and rebuilds sixteen pinned dependency sources, plus missing cache objects if needed. Default per-process memory limit: 6144 MB.

[SHA256SUMS](SHA256SUMS) pins inputs; [audited-declarations.tsv](audited-declarations.tsv) records all 509 audits with only the standard Lean axioms. [verification.json](verification.json) records scope and replay counts.
