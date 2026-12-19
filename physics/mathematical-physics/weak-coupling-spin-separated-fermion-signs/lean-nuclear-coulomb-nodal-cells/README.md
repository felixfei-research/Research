# Four to two nodal cells in a nuclear Coulomb double well

This Lean supplement covers the nodal-cell clause of the second theorem
in [A four-electron Coulomb witness](../proof.tex). The model has two
electrons per spin, the one-body potential
(-|x-Re_3/2|^{-1}-|x+Re_3/2|^{-1}), and the normalized determinant
of the two occupied orbitals in each spin block.

`QMCFinite.nuclear_two_centre_exact_four_then_two` proves that there are
four actual connected components of the nonzero locus at zero interaction
and exactly two for all sufficiently small positive interaction. The proof
derives the strict sign of the reduced-resolvent correction at the mirror
double node. It uses the on-diagonal/off-diagonal Euclidean heat-kernel
comparison and proves strict Coulomb Fourier positivity for the nonzero
continuous heat source using Fourier inversion. A short translation
within the mirror plane avoids electron collisions and both nuclei. The
transverse crossing and both sign-orbit arguments then identify all
components, not just the components traversed by a chosen path.

The input interfaces specify the simple weak ground forms, regular
mirror derivative, classical Coulomb heat and reduced-resolvent
representations and their integrability, local transverse charts,
collision avoidance, compact perturbation estimates, and weak-form
nodal restrictions. The proof does not construct the physical
Schrödinger operator, heat kernel or ground branch, and does not
formalize the separated-sign energy expansion or its coefficient.

Reproduce with `./verify.sh /path/to/prepared/.lake/packages` using Lean
4.24.0 and the pinned Mathlib cache. Only Lean and Mathlib packages are
required; the verifier recompiles all ten modules in a fresh directory
and checks the axiom output for five stated results.
