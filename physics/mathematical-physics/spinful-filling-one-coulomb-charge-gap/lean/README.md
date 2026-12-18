# Finite integer-occupation detector

This module verifies the real finite detector in “Integer occupations,” public revision f53a01fb6bbba7e7c731efc87e329ba0a58d39b1, proof.md blob 4b1af194be71d1c7783c81c34b4bc2d962a0bf07. For ternary digits and 0 < r < 1/2, it constructs the first nonzero digit in the nonzero branch, proves geometric tail bounds, and proves the exact X-squared bound for Y. The zero branch is included. It does not prove any Fock, Weyl, or Coulomb charge-gap result.

## Verify

Use Lean 4.24.0 and the checked-in dependency lock:

    lake exe cache get
    bash verify.sh

The verifier checks compiler and dependency pins, builds the module, and audits both named theorems.
