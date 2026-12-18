# Negative-half-axis coefficient monotonicity

This module verifies the first polynomial coefficient argument after (9) in Part III §2.3 of the thermal Gaussian paper at public revision 74f9a5204a080003024c4a5b6308e0dc4f451e09 (proof.md blob 6e13c0c782d9dda296d560dc01c2fed5366b9afd). Writing m=n−1, it expands the binomial, cancels the constant and factors out b, proves nonnegative coefficients and monotonicity for b≥0, and compares every b≥1/2 with the endpoint 1/2. It does not prove the companion coefficient argument, any series interchange, (9), or the Gaussian norm theorem.

## Verify

Use Lean 4.24.0 and the checked-in dependency lock:

    lake exe cache get
    bash verify.sh

The verifier checks compiler and dependency pins, builds the module, and audits the three named theorems.
