# Finite Bernstein rollout of the observed response

This verifies the finite linear rollout in §6.3 under the stated observed-semigroup hypotheses. `MZResidue.Bernstein.observed_finite_bernstein_rollout` starts from the original memory kernel and its exact Laplace symbol. It keeps the actual residue modes, constructs a continuous-time autonomous model with the stated complex state count, and uses its actual matrix readout in the ordered perturbation identity. The weighted all-time response error is bounded by the exact (M.16) tail estimate with its (M.15) denominator, giving the stated O(1/n) bound under the smallness condition with the actual weighted norm product q. The decay margin is the verified half-strip margin.

This does not assert noisy-data recovery, a projected path-law approximation, or verification of all of Theorem 5.

## Replay

In a disposable checkout with official build artifacts prepared for the existing pinned lock, run:

```sh
lake env bash verify-bernstein-rollout.sh
```

The runner checks the exact compiler, proof and audit sources, lock, and clean pinned dependencies before and after replay. It builds the transitive local import closure of the rollout audit from source in one fresh temporary output directory, without rerunning unrelated audits or loading precompiled local proof modules. It then runs `VerifyBernsteinSection.lean`. It does not fetch dependencies or alter existing targets or verifiers.
