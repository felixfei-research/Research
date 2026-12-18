# The scale-optimized thin-corner variational rate

This verifies Eq. (4) in Part III, Section 1 of [the random-displacement manuscript](../proof.md), on its nonnegative smooth compactly supported test core with unit square mass. The energy is the integral of the actual Fréchet gradient paired with the positive definite tensor. The test class is constructed, and a physical dilation places exactly the fraction d/(d+2α) of the unit budget in kinetic energy. A global weighted arithmetic-geometric mean bound proves the optimized value, without assuming attainment of the infimum over profiles.

For a real positive definite symmetric tensor D, the proof constructs its square root from an orthonormal eigenbasis. An L²-preserving linear change of variables, using the determinant rule for Haar measure, proves the exact anisotropy factor √det D. The result uses a fixed Lebesgue (more generally, additive Haar) normalization throughout. The smooth-core reduction is the one stated in the manuscript; this supplement does not formalize the approximation from weak H¹ functions, the positivity of the infimum, the integrated density of states, or Poisson edge statistics.

Build with Lean 4.24.0 and prepared dependency checkouts at the commits in `DEPENDENCIES.txt`:

```sh
./verify.sh /path/to/.lake/packages
```

The runner builds in disposable scratch and audits the theorem statements and axiom dependencies.
