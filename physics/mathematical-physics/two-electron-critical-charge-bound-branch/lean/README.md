# Lean certificate: the finite critical-charge quasimode residual

Companion to “Quasimodes and endpoint derivatives” in Felix Dongting Fei’s two-electron critical-charge manuscript (17 December 2026).

Given the coefficient recurrence and the zero-order equation on a common module with linear maps A and W, the certificate derives the exact residual of the truncated vector and scalar polynomials at every truncation n, including zero. It reindexes the low-degree convolution by a finite bijection, cancels all degrees through n, and retains precisely the z^(n+1) W u_n term minus the high-degree product terms. This verifies the algebraic step, not the analytic domain, spectral argument or remainder estimates.

With Elan, run from this directory:

```sh
lake exe cache get
lake build QuasimodeResidual
lake env lean Verify.lean
```
