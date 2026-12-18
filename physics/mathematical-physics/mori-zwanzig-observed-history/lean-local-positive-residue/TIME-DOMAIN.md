# Continuous observed-memory kernel and its exact Laplace transform

This verifies the continuous kernel in (M.5) of Theorem 5, §6.1, using the [uniform high-frequency bound](HIGH-FREQUENCY.md). With the stated compression, contraction, and six-derivative decay hypotheses, `MZResidue.actual_memory_bromwich` constructs a continuous kernel comprising the finite oscillatory contribution with positive semidefinite residues and exact kernel ranges, and a continuous exponentially decaying fast term. The fast term combines the three shifted inverse-transform terms and a convergent vertical-line integral. The proof moves the contour between vertical lines and justifies the transform calculation by an integrable majorant. The Laplace transform in the positive real half-plane equals the original observed-memory symbol in (M.2).

This does not establish the first- or second-time-derivative decay bounds in (M.6), the Volterra equation (M.7), a cutoff, or an approximation theorem.

## Replay

Use a disposable checkout with the official build cache prepared for the existing pinned lock, then run:

```sh
lake env bash verify-contour.sh
```

The script compiles and audits the residue, strip, analytic-remainder, and high-frequency modules in order. It then compiles `MZStripContourDraft.lean` and runs `VerifyBromwich.lean`. It uses one temporary output directory and checks the exact compiler, proof and audit sources, lock, and pinned dependency revisions and cleanliness before and after replay. It does not fetch a cache or change existing Lake targets and verifiers.
