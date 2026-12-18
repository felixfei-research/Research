# Two-site spectral reduction: a Lean certificate

This supplement verifies the finite block reduction in *The averaged Mott–Berezinskii law for the one-dimensional Anderson model*. At a real energy where the depleted block is invertible, restriction to the two marked coordinates is a linear equivalence between the full eigenvector kernel and the two-site Schur kernel. The inverse restores the depleted coordinates by the negative resolvent response.

The result is finite-dimensional and deterministic. It does not establish the middle-interval cofactor identity, the stochastic estimates, or the averaged Mott–Berezinskii law.

Run `bash verify.sh` from this directory with the pinned Lean 4.24.0 toolchain. The script builds with the committed dependency lock and checks the four theorem audits.
