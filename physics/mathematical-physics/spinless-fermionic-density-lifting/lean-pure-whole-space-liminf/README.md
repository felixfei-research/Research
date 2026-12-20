# Pure whole-space Levy–Lieb lower semicontinuity

This supplement concerns only the lower direction of the pure whole-space constrained search. The manuscript is
[Fei, *Strong lifting of spinless fermionic densities and continuity of the
Levy–Lieb and Lieb functionals*](https://github.com/felixfei-research/Research/blob/fc7df03b4d5104bf6a3dd2705b7cdde6e4bf197f/physics/mathematical-physics/spinless-fermionic-density-lifting/spinless-fermionic-density-lifting.tex).

The exact endpoint is
`FermionicCompactness.literal_pure_LevyLieb_whole_space_liminf`,
SHA-256 `b0fc616fc5e00c892ee478653c43a513e4967e97543e36dff815c5bcf3943ee9`.
It proves the **lower** direction of the pure constrained-search result in
§4 over all positive dimensions and particle counts in the whole space.
The literal infimum is over Borel-measurable, normalized complex spinless
antisymmetric wavefunctions deriving the prescribed one-body density from
true coordinate integration. Each kinetic witness is an actual Cartesian
weak derivative on real and imaginary parts. The energy is the sum of their
squared L² norms plus the actual expectation of a nonnegative measurable
pair potential summed over unordered pairs. The one-sided result only needs
strong L² convergence of the roots, which follows from the paper's strong
H¹ input. Finite potential expectation appears in competitor eligibility;
excluding an infinite-energy competitor does not change a nonnegative
extended-real infimum. The theorem takes nonnegative finite measurable
representatives rather than separately proving independence of representative
classes. No formal upper, density-lifting, bounded-domain/Dirichlet, mixed-state,
spinful, or whole-paper claim.

## Reproduction

1. Verify SOURCES.sha256; SOURCE_DAG.json is in topological order and lists
   all direct base-provider pins, including the generated RealL2 alias.
   Copy only these exact sources to a **disposable** checkout of the
   already public §2 Lean package, following its Lean 4.24.0 and Mathlib
   f897ebcf… pin and source-only hydrator. Retain its attribution, license,
   and notices.
2. Register a second local library in that disposable Lake package:
   `[[lean_lib]]`, `name = "FermionicCompactness"`,
   `globs = ["FermionicCompactness.+"]`. Build the terminal module with
   `lake build +FermionicCompactness.PureConstrainedLiminf`.
3. From the same environment run
   `lake env lean PureLiminfIndependentAudit.lean`, checking the printed
   statement, actual model and transitive axiom set for both endpoints.
   Expected standard declarations only are `propext`, `Classical.choice`,
   `Quot.sound`; verify rather than assume that outcome.
4. Compare the pinned original paper §4 with the actual state normalization,
   first marginal multiplicity, full kinetic coefficient, real+imaginary
   weak-gradient characterization, subsequence, Fatou, literal pair
   expectation, and strict-sublevel selection for the actual sInf. Record
   any scope mismatch or missing assumption explicitly.

No prebuilt Lean objects, machine paths, native logs, credentials, or private
dependency source URLs are in this source package. An independent replay rebuilt the 18 new sources and the audit against the exact previously verified Section 2 providers. The two named endpoints used only the standard axioms listed above. This is not a cold rebuild of all providers.
