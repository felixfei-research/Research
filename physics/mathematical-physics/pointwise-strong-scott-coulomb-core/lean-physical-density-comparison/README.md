# Physical spin density regularity and relative Strong Scott comparison with explicit model inputs

This source-only supplement extends [the local physical force package](../lean-local-physical-force/README.md) for the [paper](../pointwise-strong-scott-coulomb-core.pdf). Prior packages and manuscript are unchanged.

The physical ground eigenvector with the original fermionic Rayleigh lower bound and nonnegative nuclear charges gives the exact physical spin-summed continuous density. Universal nested smooth tag cutoffs are constructed, with support within B4 and the inner cutoff equal to one on B1. Actual affine conjugation gives the pointwise physical density scaling a³ rho(p+a x) and scaled nuclei (R−p)/a. The free operator Fourier-unitary graph yields local spectral density data directly from the true L²/H² cutoffs, without an independent L¹ graph or Fourier amplitude hypothesis. The actual integrated spin-summed B4 mass and uniform B1 center/one-half Hölder estimate follow, with a single coefficient chosen before particle counts, charges and geometry. The physical inner nuclear total-charge and outer pointwise budgets follow from the overall charge bound and explicit large-Z separated-nuclei geometry. The final theorems actual_ground_growing_core_relative_separated and actual_ground_growing_core_positive_separated give a physical relative Strong Scott growing-core power bound and positive density when the explicit relative bound is below one. The named RawScottModelInputs remain genuinely external: the inner B4 L1 four-term raw density comparison, local hydrogenic model mass and center/lower/upper and Hölder estimates, and outer raw B4 TF comparison and model constant mass/center bounds. Those external hydrogenic/Ivrii/TF estimates and the existence of a physical ground vector are not formalized here. This verifies the actual many-electron local regularity and comparison chain conditional on those stated inputs, not the full unconditional Strong Scott theorem or general molecular density positivity.

## Replay

206 modules: 18 new and 188 byte-identical shared sources. 480 distinct explicit declaration audits, 33 new. Use Python 3, Git, Lean 4.24.0 and pinned Mathlib revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7:

```sh
lake exe cache get
python3 replay.py
```

The runner checks exact source order, fingerprints, package revisions and 137 toolchain modules. It constructs fresh project objects in an isolated temporary workspace and rebuilds sixteen pinned dependency sources, plus missing cache objects if needed. Default per-process memory limit: 6144 MB.

[SHA256SUMS](SHA256SUMS) pins inputs; [audited-declarations.tsv](audited-declarations.tsv) records all 480 audits with only the standard Lean axioms. [verification.json](verification.json) records scope and replay counts.
