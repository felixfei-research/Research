# Spherical Fisher–Hartwig: non-finite normalization at charge ≥ 2

The paragraph following Theorem 2 of [the manuscript](../proof.md) states that the uncapped negative-power normalization is not finite at charge γ ≥ 2. This extension proves the exact finite-N assertion at the chart origin: for every positive particle count and every real γ ≥ 2, the nonnegative expectation of the product of the actual chord insertions is infinite. The law is the normalized spherical Vandermonde ensemble in the manuscript's stereographic coordinates; Lean proves that this law has mass one. The proof derives divergence on a punctured planar disk and uses a volume-positive neighborhood in which the other particles stay away from the singularity and the Vandermonde factor stays positive. No finite cap, Gaussian chaos convergence or infinite-N assertion is made.

This extension imports unchanged modules from the exact finite cap-quotient supplement. In the same prepared Lean 4.24.0 and locked Mathlib environment, add the directory holding the already compiled FinalFisherHartwig.olean and its imports to LEAN_PATH, then run:

    out="$(mktemp -d)"
    lean -j1 -o "$out/CriticalCharge.olean" CriticalCharge.lean
    LEAN_PATH="$out:$LEAN_PATH" lean -j1 VerifyCriticalCharge.lean
    rm -rf -- "$out"
