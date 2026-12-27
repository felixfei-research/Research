# Physical Strong Scott comparison from Ivrii estimates and Thomas–Fermi variational inputs

This source-only supplement extends [the hydrogen model comparison package](../lean-hydrogen-model-comparison/README.md) for the [paper](../pointwise-strong-scott-coulomb-core.pdf). Prior packages and manuscript are unchanged.

This supplement derives the normalized inner and outer physical B4 errors rather than assuming them. Exact affine cell Jacobians and local shell geometry, and the stated external Ivrii inner comparison (arXiv:1908.05478v6 Corollary 1.4(i)) and outer first-branch estimate (arXiv:1906.00611v4 Eq. (5.7)), give the rescaled L1 bounds. The spin-two scaled hydrogen center is obtained from the external spinless Coulomb spectral-density tail. Actual near and far nuclear-potential estimates, the stated Thomas–Fermi Euler relation, positive-part Weyl power Lipschitz bound, and literal screened potential yield the normalized Thomas–Fermi-to-hydrogen center comparison. The exact translated three-dimensional near Coulomb kernel L^{5/2} integral and Hölder near/far screening estimate derive the global screening bound and kinetic norm from nonnegative integrable L^{5/3} Thomas–Fermi density, mass and nonpositive physical variational energy with the actual Hartree and nuclear terms. The final theorem actual_ground_scott_from_ivrii_tf_energy proves the relative growing-core density comparison and strict positivity when the explicit relative error is below one, with no assumed raw B4 comparison, kinetic norm or global screening bound. External inputs remain the cited Ivrii comparison estimates and physical applicability, the Thomas–Fermi nonnegative integrable L^{5/3} density, mass, variational nonpositive energy, Euler relation and chemical-potential bound, the actual hydrogen spectral eigenfamily with pointwise HasSum, the classical two-sided pointwise profile and tail, and the physical ground eigenvector/Rayleigh minimum. The cited literature proofs, Thomas–Fermi minimizer construction and hydrogen spectral basis construction are not formalized. This is not an unconditional Strong Scott theorem or a general interstitial density-positivity theorem.

## Replay

243 modules: 22 new and 221 byte-identical shared sources. 558 distinct explicit declaration audits, 49 new. Use Python 3, Git, Lean 4.24.0 and pinned Mathlib revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7:

```sh
lake exe cache get
python3 replay.py
```

The runner checks exact source order, fingerprints, package revisions and 137 toolchain modules. It constructs fresh project objects in an isolated temporary workspace and rebuilds sixteen pinned dependency sources, plus missing cache objects if needed. Default per-process memory limit: 6144 MB.

[SHA256SUMS](SHA256SUMS) pins inputs; [audited-declarations.tsv](audited-declarations.tsv) records all 558 audits with only the standard Lean axioms. [verification.json](verification.json) records scope and replay counts.
