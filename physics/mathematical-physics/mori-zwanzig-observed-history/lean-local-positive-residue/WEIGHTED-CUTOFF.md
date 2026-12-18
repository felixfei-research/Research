# Weighted bounds for the pole-preserving memory cutoff

This verifies (M.9)–(M.10) under the stated observed-semigroup assumptions. The theorem `MZResidue.Weighted.observed_weighted_pole_preserving_cutoff` identifies the true memory kernel by its original Laplace symbol and uses the unique continuous integrated response to the cutoff that keeps all pole modes and truncates only the fast part. Both weighted Euclidean operator-norm estimates concern this corrected cutoff. The weighted supremum is the essential supremum over positive times. The smallness parameter qα is the product of two actual weighted norm integrals, with no dimension factor. The theorem gives the discounted fast-tail estimate with the verified half-strip decay margin from [(M.6)](FAST-MEMORY-DERIVATIVES.md). This is not a raw-cutoff estimate or a proof of all of Theorem 5.

## Replay

In a disposable checkout with the official prepared build artifacts for the existing pinned lock, run:

```sh
lake env bash verify-weighted-cutoff.sh
```

The script builds and audits the existing chain through the [Gram cutoff bound](GRAM-CUTOFF-BOUND.md), then builds the four weighted-cutoff modules in order and runs `VerifyWeightedCutoff.lean`. It uses one temporary output directory and checks the compiler, proof and audit sources, lock, and pinned dependency revisions and cleanliness before and after replay. It does not fetch a cache or change existing Lake targets or verifiers.
