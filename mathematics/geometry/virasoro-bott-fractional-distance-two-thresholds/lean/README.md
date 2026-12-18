# Virasoro–Bott angular integral estimate

This Lean module covers one estimate in “Exact central increments below the critical index,” in the manuscript at public revision 5e5a84a8 (TeX blob fffe88cf3a1cb2f578c7e132e3354fa134018ad4).
For 0 ≤ δ ≤ 1/2 it proves that the absolute value of the displayed angular integral with its −πn prefactor is at least π² n δ²/27. It uses cos z ≥ 1/2 on [0, π/3] and the nonnegative remainder of the integral. It does not derive the horizontal lift, cancellation, angular change of variables, or either distance threshold.

## Verify

Use Lean 4.24.0 and the checked-in Mathlib/dependency lock. In a clean project, run:

    lake exe cache get
    bash verify.sh

The verifier checks the compiler and dependency pins, builds the module, and audits `VirasoroBott.loop_increment_lower` for standard Lean axioms.
