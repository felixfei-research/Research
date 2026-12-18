# Uniform convergence of the pole-preserving memory cutoff

This verifies the corrected-cutoff convergence conclusion in §6.2 supporting Theorem 5, using the actual observed-memory symbol from the compressed contraction semigroup. Under the stated hypotheses, `MZResidue.Corrected.observed_pole_preserving_integrated_convergence` retains all original imaginary-axis pole terms and truncates only the continuous fast memory term. It constructs the unique continuous integrated response, which agrees exactly with the uncut response through the cutoff. For sufficiently large cutoffs the error is exponentially small uniformly over all nonnegative times, including when the pole catalogue is nonempty. This is a different cutoff from the [raw sharp cutoff](RAW-CUTOFF-DICHOTOMY.md).

This does not establish (M.6) derivative decay, classical differentiability of the cutoff responses, the explicit (M.12) coefficient, or all of Theorem 5.

## Replay

In a disposable checkout with the official build artifacts prepared for the existing pinned lock and the [previous replay prerequisites](RAW-CUTOFF-DICHOTOMY.md), run:

```sh
lake env bash verify-corrected-cutoff.sh
```

The script builds and audits the earlier modules through the raw cutoff dichotomy, then compiles `MZCorrectedPicardDraft.lean`, `MZCorrectedIntegratedDraft.lean`, and runs `VerifyCorrectedCutoff.lean` in that order. It uses one temporary output directory and checks the compiler, proof and audit sources, lock, and pinned dependency revisions and cleanliness before and after replay. It does not fetch a cache or change existing Lake targets or verifiers.
