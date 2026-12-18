# Uniform high-frequency bound for the observed memory symbol

This verifies the fourth-order frequency estimate in Theorem 5, §6.1, following the [analytic pole subtraction](ANALYTIC-REMAINDER.md). Starting with the actual compressed contraction semigroup and the stated smoothness and exponential decay through six derivatives of its observed entries, `MZResidue.actual_memory_strip_fourth_order` retains the finite pole catalogue and the open-half-plane analytic remainder. It subtracts three matrix terms in powers of `(z+b)⁻¹` with `b > γ₀`. In the narrower closed half-plane `Re z ≥ −η/2`, the resulting remainder is bounded by `A/|z|⁴` uniformly for sufficiently large `|z|`, in the finite matrix entrywise supremum norm. This is the frequency-side estimate used for (M.5), not the contour inversion formula or a time-domain cutoff.

## Replay

Use a disposable checkout with the official build cache prepared for the existing pinned lock, then run:

```sh
lake env bash verify-asymptotic.sh
```

This compiles the seven residue modules, the three strip modules, the pole subtraction module, and `MZStripAsymptoticDraft.lean`, with the corresponding four audits in order. It uses one temporary output directory, checks the official pinned compiler, exact sources and lock, and dependency revisions and cleanliness before and after replay, and does not fetch a cache or change existing Lake targets or verifiers.
