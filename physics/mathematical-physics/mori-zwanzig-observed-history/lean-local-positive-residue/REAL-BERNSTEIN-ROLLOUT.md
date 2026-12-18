# Real state-space realization of the Bernstein rollout

This verifies the real-model clause of §6.3. Starting with the original compressed contraction semigroup and the stated regularity and decay assumptions, `MZResidue.FiniteAuxiliary.RealData.actual_real_semigroup_bernstein_rollout` assumes a real-linear ambient symmetry that conjugates the inner product, commutes with the semigroup on nonnegative times, and fixes the resolved basis. It derives conjugate pairing of the actual imaginary-axis poles and residues, and reality of the reconstructed fast kernel on nonnegative times. The full kernel has the exact original observed-memory Laplace transform on Re z > 0.

The theorem constructs the real restriction of the complex Bernstein model, with real dimension d + Σ rank(Rj) + (n+1)d, and proves exact trajectory equality for real resolved initial states and zero auxiliary initial states. The [earlier complex rollout supplement](BERNSTEIN-ROLLOUT.md) separately proves its weighted error estimate; this real-model theorem does not itself export a new weighted error inequality or verify all of Theorem 5.

## Replay

In a disposable checkout with official build artifacts prepared for the existing pinned lock, run:

```sh
lake env bash verify-real-bernstein.sh
```

This compiles the exact local import closure into a fresh temporary directory and runs `VerifyRealBernstein.lean`. It checks the compiler, exact proof and audit sources, lock, and clean pinned dependency revisions before and after replay. It does not fetch dependencies or replace any existing targets or verifiers.
