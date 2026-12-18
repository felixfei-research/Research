# Lean certificate for the ten-stage Runge–Kutta tableau

This supplement checks the exact rational tableau in the accompanying energy-stability paper. It verifies the stage abscissae, the vector Ac, all eight fourth-order algebraic conditions, and the violation of the fifth-order moment condition: the computed value is 77/384 rather than 1/5.

It does not verify the determinant or rank tests, stability bounds, nonlinear energy stability, or the general theorem relating algebraic order conditions to convergence of Runge–Kutta methods.

Using Lean 4.24.0 (no Mathlib), run:

```sh
lean RK4OrderCertificate.lean
```

The four theorem and axiom audits are included in the source. Lean's kernel checks the closed rational calculations.
