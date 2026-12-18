# Monodromy and period obstruction

This module checks the final period contradiction in “A signed norm and the harmonic obstruction” at public revision 5a993c26 (proof.md blob 9c6c12ed5be2b1aa1ba7b0fb059eeca3d90d5c90). For the supplied lift of the derivative, equal endpoint derivative values force the exponent in (−2, −1] to be −1. The product with the loop tangent then equals i c. Given the stated chain-rule derivative on the interval, the fundamental theorem of calculus contradicts equality at the primitive's endpoints. It does not establish the geometric reduction, the holomorphic power representation, the chain-rule hypothesis, or the quantum-layer conjecture.

## Verify

Use Lean 4.24.0 and the checked-in dependency lock:

    lake exe cache get
    bash verify.sh

The verifier checks the compiler and dependency pins, builds the module, and audits both named theorems.
