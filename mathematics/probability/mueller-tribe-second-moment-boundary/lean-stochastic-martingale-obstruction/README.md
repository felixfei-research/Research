# Mueller–Tribe: from scalar test martingales to the two-point obstruction

This formalization concerns the nonexistence direction (Theorem 2) of
[the manuscript](https://github.com/felixfei-research/Research/blob/701eb9ba9088088aa7cc8e0cf0e7f8f8cbe90c33/mathematics/probability/mueller-tribe-second-moment-boundary/proof.md).
The terminal theorem is `MuellerMartingale.actual_martingale_nonexistence_of_classical_inputs`.
It constructs the expected product of the sample measure with itself, transforms
it by the actual centre–relative isometry, derives Eq. (11) for every compactly
supported C² test, and invokes the official positive-pair contradiction at the
same deterministic initial product law. The source is the measure with the
singular density, including its prescribed value on the collision diagonal.
Compact kinetic and source masses and mixed-bracket integrability are derived,
not assumed, and both unlocalized stochastic terms have zero expectation.

## Classical inputs

- `ActualMartingaleReadouts` supplies the scalar weak test processes and their
  drift, brackets, Doob control and classical pathwise product Itô/BDG interface.
  Joint measurability of the product-measure family is stated separately. No
  expected pair equation or compact-source time integrability is supplied.
  Continuous stochastic integration and the solution theory are not constructed.
- `TensorDensityForPair` is a deterministic approximation input. François
  Trèves, *Topological Vector Spaces, Distributions and Kernels*,
  [Lemma 15.1, Corollary 2 and the proof of Theorem 39.2](https://rexresearch1.com/TopologyLibrary/TopologicalVectorSpacesTreves.pdf#page=409)
  give the relevant construction: approximate a compactly supported C²
  function by polynomials in compact-open C², and multiply each approximant
  by two fixed smooth cutoffs equal to one near the two support projections.
  Every real polynomial is a finite sum of separated monomials, the product
  cutoffs put every term on a common compact rectangle, and C² convergence
  on that rectangle gives bounded and uniformly convergent tests and
  Laplacians. The orthogonal normalization preserves the kinetic operator.
  The classical approximation theorem is not reconstructed in Lean.
- `IndependentPairObstruction` names the public comparison and trial inputs:
  heat/Dirichlet and spectral facts, mollifier, annular trial including the
  strict Hardy branch, free-kernel bounds and the positive initial test.
  The supplement does not derive the physical heat inputs or annular trial
  data directly from the printed numerical regime alone.

This is not a construction of the SPDE, the critical/subcritical existence
direction, or an unconditional proof of the full manuscript.

## Reproduction

Run `./verify.sh /path/to/prepared/.lake/packages /path/to/official/lean-positive-pair-obstruction /path/to/official/lean`
with Lean 4.24.0 and the pinned Mathlib cache. Use the exact official provider
folders at the manuscript pin above. The verifier checks the exact provider
source hashes and order, hashes of the local package, and exact dependency
revisions; it compiles the provider and local modules serially in disposable
scratch and checks the named axiom audits. No local project build outputs
are required. The Mathlib dependency cache must already be prepared.
