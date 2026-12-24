[Research](../../README.md) / [Mathematics](../README.md)

# Numerical analysis

## [Energy stability of explicit Runge–Kutta methods](explicit-runge-kutta-energy-stability/README.md)

The answer depends on what the time step may depend on.

**Fixed field and state.** There are energy-stable methods of arbitrarily high order when the step threshold may depend on the autonomous semibounded locally Lipschitz field and the initial state.

**Uniform restriction.** With a uniform state-Lipschitz step bound the sharp ceiling is order four. A ten-stage method attains it. Order four is also sharp for the unrestricted pointwise nonautonomous problem.

[Paper](explicit-runge-kutta-energy-stability/proof.pdf) · [Exact tableau check](explicit-runge-kutta-energy-stability/verify-rk4.py) · [One-step stability in Lean](explicit-runge-kutta-energy-stability/lean-energy-stability/README.md)

---

[All papers](../../catalog/index.md) · [Lean](../../catalog/formalization.md)
