# When the raw sharp memory cutoff converges

This verifies the qualitative sharp-cutoff dichotomy in §6.2 supporting Theorem 5. Under the stated compression, regularity, and decay hypotheses, `MZResidue.observed_sharp_cutoff_iff_no_poles` uses one fixed continuous memory kernel, explicitly identified by its exact Laplace transform on Re z > 0 as the actual observed-memory symbol, and the unique continuous integrated response at each raw cutoff. These responses converge uniformly over all nonnegative times to the uncut response as the cutoff tends to infinity if and only if the actual imaginary-axis pole catalogue is empty. When the catalogue is empty, the separate theorem `MZResidue.observed_no_pole_sharp_cutoff_convergence` gives a uniform exponential error bound with the same exact Laplace identification of the kernel. When it is nonempty, the [persistent first-passage error](PERSISTENT-CUTOFF.md) rules out uniform convergence.

This result concerns the integrated raw sharp-cutoff equation. It does not establish a separate classical differentiability theorem, (M.6) derivative decay, the explicit coefficient in (M.12), or convergence of a pole-preserving cutoff.

## Replay

In a disposable checkout with the official build artifacts prepared for the existing pinned lock and the [previous replay prerequisites](PERSISTENT-CUTOFF.md), run:

```sh
lake env bash verify-cutoff-dichotomy.sh
```

The script builds and audits the earlier modules through the persistent-cutoff result, then compiles `MZCutoffFastTailDraft.lean`, `MZCutoffDichotomyDraft.lean`, and runs `VerifyCutoffDichotomy.lean` in that order. It uses one temporary output directory and checks the compiler, proof and audit sources, lock, and pinned dependency revisions and cleanliness before and after replay. It does not fetch a cache or change existing Lake targets or verifiers.
