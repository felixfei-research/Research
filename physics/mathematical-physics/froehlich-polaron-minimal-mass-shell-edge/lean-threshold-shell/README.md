# Physical threshold and vacuum-weight estimates

Lean verification of the indicated part of [the manuscript](../froehlich-polaron-minimal-mass-shell-edge.tex).

Checks the physical residual-momentum shell integrals, the form-factor lower bound and scalar pull-through inequality under the specified residual and cutoff graph hypotheses, the divergent quadratic-threshold exclusion for number-domain vectors, and the subthreshold vacuum-weight upper bound.

The uncut Fock-space operator and number form, cutoff convergence/identities, positivity and residual ground-state construction, actual physical spectral eigenvectors and the global dispersion theorem are separate inputs, not formalized here.

Replay using Lean 4.24.0 and Mathlib at revision `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. In a fresh working directory using the pinned dependencies, compile these files in order:

```sh
lake env lean -o FroehlichMassEdgeActualPhysicalShell.olean FroehlichMassEdgeActualPhysicalShell.lean
lake env lean -o FroehlichMassEdgeActualScalarPoleEstimate.olean FroehlichMassEdgeActualScalarPoleEstimate.lean
lake env lean -o FroehlichMassEdgeActualUncutScalarLimit.olean FroehlichMassEdgeActualUncutScalarLimit.lean
lake env lean -o FroehlichMassEdgeActualCutoffResolventGraph.olean FroehlichMassEdgeActualCutoffResolventGraph.lean
lake env lean -o FroehlichMassEdgeActualAbsenceAndVacuumWeight.olean FroehlichMassEdgeActualAbsenceAndVacuumWeight.lean
```

[Verified statements and exact source hashes](native-audit.json).
