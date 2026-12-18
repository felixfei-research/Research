# Finite Frobenius probe amplification

Part II §5, equation (12), Caflisch–Luke variance-growth manuscript at ec40a73eb88fb29f9b2f8499e11a7670ced68a16, proof.md blob edbb9e2555caf17147a7b3187f54e049507407fd. For supplied nonzero pairwise-orthogonal sampled vectors, this module proves orthonormality of the full normalized outer-product probes and the finite Frobenius Bessel inequality. The matrix is allowed to have zero diagonal as in the manuscript; probe diagonals are retained. The proof does not establish sampled Fourier orthogonality or any grid, Stokes, Palm, or scaling result.

## Verify

Use Lean 4.24.0 and the checked-in dependency lock:

    lake exe cache get
    bash verify.sh

The verifier checks compiler and dependency pins, builds the module, and audits both named theorems.
