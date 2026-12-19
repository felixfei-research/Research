# Strict scalar and Dirac Faber–Krahn comparison on C² domains

This supplement checks the [C² case](../proof.md#the-c2-case) of the
printed theorem. For the fixed-area disk it gives the scalar eigenvalue
inequality at every positive boundary parameter, with equality only
for disks. It also proves the original Dirac inequality and its
equality restriction for nonnegative masses and boundary angles
strictly between −π/2 and π/2.

The proof uses the existing conformal-exhaustion scalar comparison and
its physical chart and form identifications. In the equality case it
takes the regular latitude superlevel disks and their limiting area
from the credited Ammari–Qiu coarea argument (Theorem 6.1 and §§7.1–7.5)
as applied to the C² limiting sphere map. It does not reprove that
limiting-map regularity or the application of the coarea inequalities
to it. The domain is not assumed to be a disk. The nesting inequality
gives convergent centers, the limiting radius comes from the areas,
and the actual union is the corresponding open disk. A proper open
extension would have positive additional area.

For the Dirac step the supplied first-eigenvalue correspondence is
Durán–Mas–Sanz-Perela, Proposition 3.2 and Lemma 3.1, with the stated
graph forms and physical volume and boundary-trace terms. The proof
derives positivity of the boundary slope and monotonicity of the
scalar bottom divided by the scalar boundary parameter. These give
the comparison for the literal first Dirac eigenvalues, not an
assumed cross-domain Dirac inequality. The construction of the
operators and of their trace domains, multiply connected domains,
zigzag endpoints, and negative masses are not covered.

Use Lean 4.24.0 and the pinned prepared Mathlib cache with

    LEAN_BIN=/path/to/lean ./verify.sh /path/to/.lake/packages /path/to/manuscript-directory

The runner checks the seven unchanged sibling Lean files by Git blob
ID and compiles in disposable scratch.
