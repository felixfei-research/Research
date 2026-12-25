# The physical coefficient and wedge-transport steps

Lean verification of the corresponding proof steps in [the audited manuscript](https://github.com/felixfei-research/Research/blob/388a4b8a79a8874d53d84ff2ec92392d08b93082/physics/mathematical-physics/laughlin-gap-slow-positive-magnetic-fields/manuscript.tex).

The actual three-body coefficient integral at rate 4/3 is evaluated for every nonnegative integer, including the exceptional zero degree. The finite odd-tail truncations have the stated uniform bound of 61/4096. For the zero-allowance four-body step, the actual wedge Gram kernel and range identity yield the positive-operator inequality from the stated Gao matrix certificate; an arbitrary jet-map congruence preserves it. The final exact constant has a positive rational margin.

The numerical entries and validity of Gao's supplied certificate, geometric Bergman and derivative estimates, finite-cutoff coefficient convergence and the infinite odd-tail sum, physical Fock-space and local-freezing identification, uniform errors, and global spectral conclusion remain external.

Replay using Lean 4.24.0 and Mathlib at revision `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`:

```sh
lake env lean -o LaughlinActualWedgeTransport.olean LaughlinActualWedgeTransport.lean
lake env lean -o LaughlinActualCoefficients.olean LaughlinActualCoefficients.lean
```

[Verified statements and exact source hashes](native-audit.json).
