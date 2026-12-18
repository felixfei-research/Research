# Lean certificate: truncated ellipsoid demagnetizing integrals

Companion to §7, Eq. (21) of Felix Dongting Fei’s mobile dipole thermodynamics manuscript.

For three positive semiaxes the certificate derives the derivative of the explicit reciprocal square-root product. It proves integrability on each finite interval [0,T] and, by the fundamental theorem of calculus, gives the exact sum of the three truncated diagonal integrals as 1 − b/W(T). It does not identify the integrals with the Newton projection or prove the infinite-volume shape law.

With Elan, run from this directory:

```sh
lake exe cache get
lake build EllipsoidTrace
lake env lean Verify.lean
```
