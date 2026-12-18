# Operator-norm decay of the first two fast-memory derivatives

This verifies (M.6) for the actual fast kernel from the compressed-semigroup reconstruction. Under the stated hypotheses, `MZResidue.TimeJet.actual_fast_time_derivatives_operator_norm` returns the fast kernel Kf, the full kernel K with the exact original observed-memory Laplace symbol on Re z > 0, and jets whose order-zero term is precisely Kf. For orders k = 0, 1, 2, it proves continuous jets and the corresponding derivative identities in the Euclidean operator norm. The identities hold for all real times for the extension used in the proof, including at 0; the decay bound holds for every t ≥ 0, including 0.

Writing a = −η/2 for the contour line, the bound is Fk exp(a t). Its constant Fk is the sum of the supremum over t ≥ 0 of exp(−a t) times the operator norm of the kth derivative of the shifted time-domain polynomial term, and 1/(2π) times the integral over real y of |a+iy|^k times the operator norm of the contour remainder V(a+iy). The contour weights are integrable for k ≤ 2. Thus the positive decay rate in this convention is η/2.

This does not establish classical differentiability of cutoff responses, the explicit (M.12) coefficient, or all of Theorem 5.

## Replay

In a disposable checkout with the official build artifacts prepared for the existing pinned lock, run:

```sh
lake env bash verify-fast-memory-derivatives.sh
```

The script rebuilds and audits the existing chain through the [pole-preserving cutoff](CORRECTED-CUTOFF.md), then builds the contour, shifted-term, actual-kernel, and operator-norm jet modules in order and runs `VerifyTimeJet.lean`. It uses one temporary output directory and checks the compiler, proof and audit sources, lock, and pinned dependency revisions and cleanliness before and after replay. It does not fetch a cache or change existing Lake targets or verifiers.
