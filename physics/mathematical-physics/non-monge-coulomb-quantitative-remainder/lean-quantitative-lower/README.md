# Quantitative lower bound for the smooth non-Monge Coulomb family

This supplement treats [the lower-bound construction](../proof.md#lower-with-global-branch-observable)
on the normalized smooth central bump and its five disjoint chart
components. With the stated geometric and weak-gradient inputs, the
lower bound is `C + √ε Z − O(ε^(3/4))` for both
the scalar bosonic and pure spin-½ fermionic constrained-search infima.
The terminal theorem is
`NonMongeCoulomb.smooth_bump_nonmonge_boson_and_pure_spin_lower`.

The proof obtains the classical energy from the actual optimal plan and
the branch observable from the three fixed marginals. The coefficient
(Z) uses half the ambient trace of the positive normal Hessian root
on each of the two unpermuted contact sheets. The proof derives the
corrected field's squared bound from cubic Taylor control and its inner
divergence error from local normal-projection and derivative estimates.
It then completes the actual complex, spin-resolved square at the
physical potential and kinetic constants and absorbs the error uniformly
over finite-energy waves, without assuming a matching upper trial.
The constrained-search statement takes the infima over nonempty
classes with the stated wave and weak-gradient readouts.

The credited smooth Coulomb charts, physical normal Hessian and tubular
jets, compact off-tube slack floor, and standard Sobolev field
integration by parts are explicit inputs. Construction of the tubular
charts and extension of the weak readouts to all wave functions are not
formalized here. The result is a lower estimate, not the upper
marginal-preserving flow construction or the full two-sided expansion.

From this directory run
`LEAN_BIN=/path/to/lean ./verify.sh /path/to/.lake/packages`.
Use the prepared official Lean 4.24.0 and pinned Mathlib cache. The
verifier checks the exact already published sibling
`lean-classical-non-monge/` provider files in order, uses a fresh
scratch directory, and audits theorem statements and axioms.
