# Lean certificate: the balanced contact-ray obstruction

Companion to the upper-bound argument in Theorem 1 of Felix Dongting Fei, *Circumradius and Dirichlet eigenfunctions for the largest-Hessian operator* (17 December 2026).

Given the positive ray values, Duhamel representation with nonnegative remainder, and the balanced contact slopes bounded above by a common supergradient, the certificate proves the phase bound κr ≤ π/2. It constructs the interior probe, derives strict positivity of every contact slope, and sums against exact positive weights to contradict balance. The geometric contact construction, viscosity reduction, derivation of the ray representation, and eigenvalue theorem are not part of this certificate.

With Elan, run from this directory:

```sh
lake exe cache get
lake build CircumradiusContact
lake env lean Verify.lean
```
