# Lean certificate: the finite Wilson torus lift

Companion to “Quotient coordinates and the upper bound” in Felix Dongting Fei, *The Exact Gauge-Invariant Poincaré Exponent for Two-Dimensional Wilson U(1)* (17 December 2026).

For a square torus of side L ≥ 2, `WilsonTorus.finite_torus_lift` constructs a positively oriented edge field with prescribed zero-total plaquette curls and any two straight-cycle periods. The proof uses explicit cyclic prefix sums and cuts and works over any additive commutative group, including the integers and the angle group. The certificate covers this finite lift; the gauge-kernel, Haar, and Poincaré arguments are separate.

With [Elan](https://github.com/leanprover/elan) installed, run from this directory:

```sh
lake exe cache get
lake build WilsonTorusLift
lake env lean Verify.lean
```

The verifier reports the theorem statements and their standard axioms: `propext`, `Classical.choice`, and `Quot.sound`.
