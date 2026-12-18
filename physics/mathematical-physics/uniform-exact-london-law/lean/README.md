# Lean certificate: coercive-form exhaustion for the London pair resolvent

Companion to the local two-site resolvent convergence in Felix Dongting Fei, *The London law for separated hydrogen atoms, uniformly in the number of atoms* (17 December 2026).

For a supplied coercive energy space, bounded inclusion into a physical Hilbert space, and a fixed source, this certificate proves a local weak-solution projection estimate and strong convergence through exhausting subspaces under small bounded perturbations tending to zero. It lifts each physical perturbation through the inclusion adjoint, without assuming that the limiting operator has discrete spectrum. It takes the weak equations, solution membership and approximants as hypotheses. It does not construct the hydrogen energy form, prove the odd-sector gap or smooth density, control varying physical sources, or establish the London asymptotic.

With Elan, run from this directory:

```sh
lake exe cache get
lake build LondonFormExhaustion
lake env lean Verify.lean
```
