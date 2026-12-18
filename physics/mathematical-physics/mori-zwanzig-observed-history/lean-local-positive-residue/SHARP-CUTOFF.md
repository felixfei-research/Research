# The exact sharp-cutoff variation formula

This verifies the sharp-cutoff case of (M.8) in §6.2, supporting Theorem 5, using the observed-memory kernel and resolved response from the [Volterra supplement](VOLTERRA.md). The cutoff kernel agrees with the original kernel through the cutoff and is zero after it. Under the stated hypotheses, `MZResidue.observed_memory_sharp_cutoff_variation` constructs a continuous integrated cutoff solution by a factorially bounded Picard series, with the original initial condition. It proves the exact cutoff-primitive transform and ordered variation-of-constants identity without commuting the matrix factors, and establishes pointwise agreement with the original response on the full closed interval up to the cutoff.

This does not establish (M.6) derivative decay, a separate classical differentiability or uniqueness theorem for general cutoff solutions, the (M.9)–(M.12) convergence conclusions, or later approximation theorems.

## Replay

Use a disposable checkout with official pinned Mathlib build artifacts prepared for the existing lock, including the Fourier inversion dependencies used by the Volterra supplement and `Mathlib.Analysis.Normed.Group.FunctionSeries`. Run:

```sh
lake env bash verify-sharp-cutoff.sh
```

The script builds and audits the earlier residue, strip, analytic-remainder, high-frequency, Bromwich, and Volterra modules, then compiles `MZCutoffPicardDraft.lean` and runs `VerifyCutoffVariation.lean`. It uses one temporary output directory and checks the exact compiler, proof and audit sources, lock, and pinned dependency revisions and cleanliness before and after replay. It does not fetch a cache or change existing Lake targets and verifiers.
