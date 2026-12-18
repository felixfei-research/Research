# Critical Hardy radial conjugation

This module verifies the classical radial identity underlying “Endpoint second moments and short-time CLT” in the Hardy-critical stochastic heat averages manuscript. It computes both derivatives of the positive-radius weight, verifies the ground-state equation and checks exact product conjugation to the two-dimensional radial operator. It does not establish the annular law, Feynman–Kac representation, or any stochastic limit theorem.

## Verify

Use Lean 4.24.0 and the checked-in dependency lock:

    lake exe cache get
    bash verify.sh

The verifier checks compiler and dependency pins, builds the module, and audits the named theorems.
