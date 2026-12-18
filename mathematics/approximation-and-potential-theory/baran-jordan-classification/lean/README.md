# Lean certificate: the explicit Baran cone obstruction

Companion to §5 of Felix Dongting Fei’s Baran–Jordan classification manuscript, in the Piazzon counterexamples.

Starting from the stated warped-product differential expression with ball eigenvalue −k, the certificate derives its trigonometric reduction and the resulting cone-coordinate expression. It checks four points inside the cone at p = 1/3 and 2/3 with z = ±e_j/6, proving that expression is not any affine polynomial for k ≥ 2. The certificate does not establish the Baran metric identification, the warped-product differential operator, or the general classification.

Only the four trigonometric derivative helpers (`csin`, `ccos`, `rsin`, `rcos`) adapt Mathlib’s [`Trigonometric/Deriv.lean`](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Analysis/SpecialFunctions/Trigonometric/Deriv.lean). The exact upstream copyright and authorship notices are retained in the helper block; the upstream Apache 2.0 license is reproduced in `LICENSE-APACHE`.

With Elan, run from this directory:

```sh
lake exe cache get
lake build BaranCone
lake env lean Verify.lean
```
