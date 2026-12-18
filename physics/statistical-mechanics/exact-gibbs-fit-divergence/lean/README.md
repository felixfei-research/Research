# Lean certificate: finite one-site detection in exact Gibbs fits

Companion to §3 of Felix Dongting Fei, *Exact Gibbs interaction fits can diverge at any prescribed rate* (17 December 2026).

The certificate verifies the integer interval enumeration, the one-site detector's value for the normalized all-plus window interaction, its cancellation on radius-supported local energies and the explicit bond, and the outside-range bond probe. It proves the bounds on the coefficients in equation (2) with the detector bound in the physical-equivalence quotient as a premise. The four-energy bound is verified for bounded representatives. The certificate covers the finite flip-cost argument.

With [Elan](https://github.com/leanprover/elan) installed, run from this directory:

```sh
lake exe cache get
lake build GibbsFlip
lake env lean Verify.lean
```

The verifier reports the Lean statements and their standard axioms: `propext`, `Classical.choice`, and `Quot.sound`.
