[Research](../../README.md) / [Mathematics](../README.md)

# Numerical analysis

## [Energy stability of explicit Runge–Kutta methods](explicit-runge-kutta-energy-stability/README.md)

[Ranocha and Ketcheson, §6](https://arxiv.org/html/1909.13215#S6) asked in 2020 whether explicit methods of order four or higher can dissipate energy for nonlinear semibounded systems. The attainable order depends on whether the step threshold may vary with the initial state.

**Pointwise stability.** Explicit methods of arbitrarily high order satisfy the energy inequality for each fixed autonomous semibounded locally Lipschitz field and initial state, with a step threshold depending on both.

**Uniform restriction.** Under a uniform state-Lipschitz step restriction, the maximal order is four, attained by a ten-stage method. Order four is also sharp for the unrestricted pointwise nonautonomous problem.

[Paper](explicit-runge-kutta-energy-stability/proof.pdf) · [Exact tableau check](explicit-runge-kutta-energy-stability/verify-rk4.py) · [One-step stability in Lean](explicit-runge-kutta-energy-stability/lean-energy-stability/README.md)

---

[All papers](../../catalog/index.md) · [Lean](../../catalog/formalization.md)
