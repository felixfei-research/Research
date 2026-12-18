# Explicit Gram lower bound for raw sharp-cutoff error

This verifies (M.12) in §6.2 supporting Theorem 5. Under the stated compression, regularity, and decay assumptions, for a nonempty observed index space and nonempty actual imaginary-axis pole catalogue, `MZResidue.Gram.observed_actual_operator_gram_lower` uses the actual observed-memory symbol, the same reconstructed kernel and its order-zero fast-memory constant from [(M.6)](FAST-MEMORY-DERIVATIVES.md), and the unique integrated raw sharp-cutoff responses. For a window length S>0, the ordered first-passage modes give a trace Gram matrix with a strictly positive least eigenvalue. For each cutoff τ>S the theorem gives a time in that window after τ at which the Euclidean operator-norm error satisfies the explicit lower bound, including the dimension factor and the exponentially small triangle-area remainder with contour decay rate η/2.

This is an estimate for the raw cutoff under those hypotheses, not verification of all of Theorem 5 or a separate classical differentiability result.

## Replay

In a disposable checkout with the official prepared build artifacts for the existing pinned lock, run:

```sh
lake env bash verify-gram-cutoff-bound.sh
```

The script builds and audits the existing chain through (M.6), then builds the three Gram modules in order and runs `VerifyActualGram.lean`. It uses one temporary output directory and checks the compiler, exact proof and audit sources, lock, and pinned dependency revisions and cleanliness before and after replay. It does not fetch a cache or change existing Lake targets or verifiers.
