# Persistent error of the sharp memory cutoff

This verifies the nonconvergence side of the sharp-cutoff result in §6.2 supporting Theorem 5. It uses the [actual continuous sharp-cutoff response](SHARP-CUTOFF.md). Under the stated hypotheses, when the actual imaginary-axis pole catalogue is nonempty, `MZResidue.observed_persistent_sharp_cutoff_obstruction` proves that for every fixed positive window there is a positive error threshold independent of the cutoff. For each sufficiently large cutoff, the error in the finite matrix entrywise supremum norm reaches that threshold at some time in the window after the cutoff. The proof decomposes the first-passage error into finite oscillatory terms and an exponentially decaying error, then uses Vandermonde independence and compactness of the phase family.

This is a qualitative lower bound. It does not establish the explicit Gram-eigenvalue coefficient in (M.12), no-pole convergence, or convergence of a pole-preserving cutoff.

## Replay

In a disposable checkout with the official build artifacts prepared for the existing pinned lock, including `Mathlib.LinearAlgebra.Vandermonde` and the previous replay prerequisites, run:

```sh
lake env bash verify-persistent-cutoff.sh
```

The script rebuilds and audits the earlier residue, strip, analytic-remainder, high-frequency, Bromwich, Volterra, and sharp-cutoff modules in order, then compiles `MZCutoffFirstPassDraft.lean` and runs `VerifyCutoffFirstPass.lean`. It uses one temporary output directory and checks the compiler, exact proof and audit sources, lock, and pinned dependency revisions and cleanliness before and after replay. It does not fetch a cache or change existing Lake targets or verifiers.
