# Classical radial comparison for the semidisk heat-flux bound

This module formalizes the classical Wronskian identity and comparison argument in “Positive angular moment” at public revision f29eefa (TeX blob 9b54e543b7a7f0a2d8a4f7665bc775487315bf65). If A is a classical radial subsolution, J is positive and solves the corresponding homogeneous equation, and the stated right limits of W and A/J exist, then A/J is nondecreasing and A(r) ≥ (πg/k)J(r). The module does not prove the distributional inequality for the angular moment, Bessel positivity or its asymptotics, the stated right limits, or the global heat-flux theorem.

## Verify

Use Lean 4.24.0 and the checked-in dependency lock. Run:

    lake exe cache get
    bash verify.sh

The verifier checks the compiler and dependency pins, builds the module, and audits both named theorems.
