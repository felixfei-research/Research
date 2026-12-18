# The exact resolved Volterra equation

This verifies (M.7) of Theorem 5, §6.1, with the same observed-memory kernel constructed in the [Bromwich supplement](TIME-DOMAIN.md). Under the stated compression, contraction, regularity, and decay assumptions, `MZResidue.actual_memory_volterra` derives the ordered matrix product transform of the forward convolution and uses Fourier inversion to identify the zero weighted residual. The resulting resolved equation holds pointwise for every nonnegative time, including the initial value, with the continuous derivative data from the hypotheses.

This does not establish the first- or second-time-derivative decay bounds in (M.6), general Volterra existence or uniqueness, a cutoff equivalence, or a later approximation theorem.

## Replay

Use a disposable checkout with the official pinned Mathlib build artifacts prepared for the existing lock, including the Fourier inversion dependencies, and run:

```sh
lake env bash verify-volterra.sh
```

The script builds and audits the earlier residue, strip, analytic-remainder, high-frequency, and Bromwich modules. It then compiles `MZVolterraDraft.lean` and runs `VerifyVolterra.lean`. It uses one temporary output directory and checks the exact compiler, proof and audit sources, lock, and pinned dependency revisions and cleanliness before and after the replay. It does not fetch a cache or change existing Lake targets and verifiers.
