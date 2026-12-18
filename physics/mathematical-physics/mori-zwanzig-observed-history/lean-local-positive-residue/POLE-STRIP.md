# Finite positive pole catalogue for the observed memory symbol

This Lean supplement verifies the local positive-residue and global finite-pole conclusions of [Theorem 5, §6.1](https://github.com/felixfei-research/Research/blob/f29eefa2959f0ff94a4ca611d45a7cf0b7c6fdab/physics/mathematical-physics/mori-zwanzig-observed-history/proof.md#61-exact-memory-and-positive-residues).

- `MZResidue.actual_memory_positive_residue` identifies the actual simple pole at a singular imaginary-axis response. Its residue is nonzero, positive semidefinite, and has range equal to the response kernel.
- `MZResidue.actual_memory_pole_catalogue` derives a finite catalogue of these poles and a strip with no additional zeros. It starts from the observed contraction semigroup and exponential bounds on the response and its first two derivatives. It obtains uniform high-frequency nonsingularity by integrating the actual Laplace transform by parts twice, then uses compactness and isolated zeros.

The source does not verify the contour inversion, time-domain cutoff, or approximation theorems. The strip conclusion identifies the possible singular points; it does not establish the paper's higher-order asymptotic expansion of the pole-subtracted transform.

## Replay

Use a disposable checkout of this package with the official Mathlib build cache prepared for the existing pinned lock. The original Lake targets and verifier are unchanged. Run:

```sh
lake env bash verify-strip.sh
```

The script checks the compiler, exact source and lock checksums, and the pinned dependency revisions and cleanliness. It rebuilds the seven local-residue modules and audits the existing endpoint, then builds the three strip modules and runs `VerifyStrip.lean` in the same isolated temporary output directory. It does not fetch a cache.
