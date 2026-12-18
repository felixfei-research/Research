# Analytic remainder after subtracting the observed-memory poles

This verifies the analytic continuation step of Theorem 5, §6.1, building on the [finite pole catalogue](POLE-STRIP.md). In `MZResidue.actual_memory_analytic_remainder`, the memory symbol comes from the actual compressed contraction semigroup. Subtracting the finite sum of its simple pole terms leaves a matrix-valued function analytic on the open half-plane Re z > −η for some η > 0. Away from the catalogue, the function equals the original memory symbol minus that sum. The catalogue may be empty.

This does not establish a large-frequency expansion of the remainder, contour inversion, a time-domain cutoff, or an approximation theorem.

## Replay

In a disposable checkout with the official build cache prepared for the existing pinned lock, run:

```sh
lake env bash verify-remainder.sh
```

The script checks the compiler, exact proof/audit sources, lock and pinned dependency revisions and cleanliness, and rechecks inputs after replay. It compiles the seven residue modules and runs their audit, compiles the three strip modules and runs their audit, then compiles `MZStripSubtract.lean` and runs `VerifyRemainder.lean`. All locally built proof artifacts stay in one temporary output directory. It does not fetch a cache or change existing Lake targets or verifiers.
