# Matched rectangular generators: a Lean certificate

For rectangles of height 1, this supplement uses the supplied inner tube-area formula and normalized Dirichlet mode list. It verifies that the width pairs (1, 3) and (2, 2) have identical summed inner tube profiles for all distances t ≥ 0, but have respectively one and zero positive lattice modes at the normalized threshold 6/5, counting multiplicity.

The rectangle formulas are inputs, not derived here. This certificate does not cover spectral zeta functions, the Weyl remainder, or the connected Jordan drum.

From this directory, run `bash verify.sh` with the pinned Lean 4.24.0 and Mathlib revision. The file prints the assumptions of both checked theorems.
