# Continuous density lifting and homotopy for finite-spin states

This supplement covers Theorem 1 and Corollary 2 of the [paper](../lieb-density-openness.pdf) on the actual Dirichlet Sobolev state and density classes. The main declarations are [`actual_complex_manuscript_main`](LiebActualComplexManuscriptTheorem.lean) and `actual_manuscript_homotopy_lift`. For the fermionic branch, N ≥ 2, finite positive spatial dimension and finite spin multiplicity, a nonempty open domain, and a fixed nonzero complete complex Hilbert fibre, the square-root-density map has a jointly continuous lift, exact right-inverse and diagonal identities, and is open. The global section, contractible fibres, and the homotopy lifting property for arbitrary topological parameter spaces are included. The symmetric branch has the paper's additional condition d(N−1) > 2.

The [literal density correspondence](LiebRecoveredPhysicalManuscriptBinding.lean) identifies the actual map almost everywhere with the square root of N times the spin-summed marginal over the original configuration domain. Dirichlet H¹₀ is the zero-extended smooth test closure; on the whole space, the ordinary distributional H¹ graph and strong completion are equivalent. The finite-spin Hilbert fibre is represented by the finite `PiLp 2` spin-string norm and permutation action, not a separately proved tensor-product isomorphism. The scope is the stated density lifting theorem and corollary, not constrained-search energy continuity or low-relative-dimension bosons.

## Dependency-closed replay

The full source closure comprises 380 proof modules and six audit roots. A fresh native clean replay of the 379 original modules and audit roots, followed by compilation of the additional physical density binding module, completed successfully on 26 December 2026. Its 1,272 distinct named declarations (1,450 printed audit occurrences) used only standard Lean axioms. The original 385 sources were already present; only the binding source is added here. An independent mathematical and native-evidence review checked the exact source, results, and manuscript correspondence; no second independent compiler run is claimed.

The [manifest](MANIFEST-FULL-PROOF.json) pins each source, its dependency order, named axiom reports, Lean 4.24.0 and Mathlib commit `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. The proof uses no external mathematical theorem premise beyond the stated domain and Hilbert-space hypotheses. See [dependency notices](DEPENDENCY-NOTICES.md).

From this directory, use the existing pinned Lake project. With its locked dependencies and their standard build cache already installed:

```sh
python3 replay_full_proof.py --check
lake env python3 replay_full_proof.py
```

A fresh checkout may prepare the pinned dependency cache with `lake exe cache get` before replay. The script verifies the actual lockfile revisions, source hashes and Lean version, then compiles the dependency closure into a fresh temporary directory, excluding old project objects, and compares the printed axiom sets. It does not install dependencies, modify the cache, or commit generated objects.

## Earlier supplements

The historical scope notes below record the partial proofs as each increment was added. The initial finite-spin sewing module verifies the exact repair under support, density and integrability inputs. The dependency-closed proof above establishes the stronger manuscript conclusion; earlier scope caveats describe those individual increments, not the new full chain.

## Replay

Use the committed Lean 4.24.0 toolchain and Lake lockfile:

```sh
lake exe cache get
lake env lean -j 1 -M 1200 LiebFiniteSpinSewing.lean
```

The four included axiom audits use only `propext`,
`Classical.choice`, and `Quot.sound`. `SHA256SUMS` pins the
proof source and replay inputs.

## Actual residual and localized Harriman determinant

Nineteen additional proof sources and 55 combined native axiom checks
verify substantial parts of Lemmas 3–4. The existing finite-spin sewing
source remains unchanged.

- Lemma 4: the literal slack factors, spin-summed component partition,
  residual identity (4), integrated mass loss, the prescribed small-slack
  and filler scales, positive-fiber derivatives and weighted gradient
  bounds, and the actual residual-gradient dominated-convergence argument.
- Lemma 3: the cumulative coordinate and integer Fourier moments,
  centered orthonormal Harriman orbitals, actual Slater determinant
  partial trace, exact real phase via reversal sign, pointwise chamber
  wall zero, derivative and normalized kinetic integrals, marginal
  energy bound, orbital directional derivative and energy, common-ball
  support and square-partition gradient budget, and countable Tonelli
  giving the signed square-norm filler's exact marginal.

The derivative estimates expose the differentiable representatives,
actual weak Sobolev chain and approximation conditions, and integrability
where required. The smooth lattice partition construction, Sobolev
trace gluing, full joint H¹ continuity of the filler and lift, physical
Poincaré/Hardy tube bounds, and the topological claims remain separate.
The complete theorem is **not** claimed as formally verified.

[Native audit](native-audit-slack-harriman.json) ·
[Build order](BUILD-ORDER-SLACK-HARRIMAN.txt)

```sh
shasum -a 256 -c SHA256SUMS
lake env sh -c 'set -e; export LEAN_PATH="$PWD:$LEAN_PATH"; while IFS= read -r f; do lean -j 1 -o "${f%.lean}.olean" "$f" || exit 1; done < BUILD-ORDER-SLACK-HARRIMAN.txt; lean AuditLiebActualFullR123.lean'
```

## Actual weighted Sobolev continuity and diagonal tube

Fourteen further source modules and 55 combined native named checks
extend the previous 19-module supplement. They verify:

- Lemma 4: bounded normalized slices and actual strong L² multiplier
  convergence, all-coordinate diagonal limits, continuity of the literal
  positive-slack weighted θ, h, and b gradients, plus the literal
  ε-regularization of θ and strong L² removal of ε from its weighted
  gradient. The weak L² test-pair gradient graph is closed and its
  compactly supported test-core closure is preserved under strong
  approximation.
- Section 4: actual shrinking tube kinetic convergence, odd exchange
  cancellation, scaled Poincaré/Hardy use with the physical inequalities
  as inputs, explicit sine/cosine cutoffs, gradient and integrated costs,
  residual (7), and the sewn strong diagonal limit under the stated
  mass and gradient hypotheses.
- Exact openness, Hurewicz homotopy-lifting and fibre-retraction/
  contraction deductions relative to the jointly continuous repair and
  ambient contraction hypotheses.

The physical weak Sobolev product and chain rules for the scalar and
wave-function representatives, zero-set locality, physical marginal
slices, full smooth lattice partition and localized filler/trace
construction, relative-space Poincaré/Hardy inequalities, and the
jointly continuous physical H¹ lift remain separate inputs or unfinished
steps. No unconditional entire-manuscript Lean verification is claimed.

[Native audit](native-audit-sobolev-tube.json) ·
[Build order](BUILD-ORDER-SOBELOV-TUBE.txt)

After replaying the preceding 19-module build in the same project:

```sh
lake env sh -c 'set -e; export LEAN_PATH="$PWD:$LEAN_PATH"; while IFS= read -r f; do lean -j 1 -o "${f%.lean}.olean" "$f" || exit 1; done < BUILD-ORDER-SOBELOV-TUBE.txt; lean AuditLiebActualFullR45.lean'
```

## Actual smooth lattice filler and Hilbert norm

Thirteen further proof sources and 68 combined native named checks
verify the concrete normalized smooth lattice partition of Lemma 3
and substantial Sobolev norm and countable continuity arguments. This
supplement resolves the smooth lattice construction left open in the
preceding package:

- A real smooth-transition product bump with plateau and compact
  support, local finite integer boxes of at most 7^d cells, exact
  normalization of the sum of squares and positivity of its
  denominator, global smoothness from finite local sums, translation-
  invariant derivative bounds and vanishing boundary derivatives.
- Actual spatial dilation in Euclidean coordinates, positive-scale
  joint smoothness and spatial derivative continuity, the stated
  support radius ell/(2√N) and O(ell⁻²) derivative-square-sum bound;
  finite heads and actual spatial tails uniformly over scales bounded
  below. The concrete partition and its cell integrability yield
  strong countable determinant vector convergence relative to the
  per-cell H¹ determinant estimates and continuity.
- Actual Hilbert norm Fréchet derivatives (regularized and away from
  zero), norm and gradient strong L² estimates, removal of the
  regularization in genuine L² value and derivative representatives,
  and passage of their supplied regularized weak test identities to
  the closed gradient graph.

Physical per-cell determinant H¹ construction and continuity,
physical weak product/chain realization and locality, Sobolev trace
and signed chamber gluing, physical marginal representation and
Poincaré/Hardy, and the complete jointly continuous lift remain
separate. The full original manuscript is **not** claimed to be
formally verified.

[Native audit](native-audit-concrete-lattice-hilbert-norm.json) ·
[Build order](BUILD-ORDER-CONCRETE-LATTICE-HILBERT-NORM.txt)

After replaying the two preceding packages in the same project:

```sh
lake env sh -c 'set -e; export LEAN_PATH="$PWD:$LEAN_PATH"; while IFS= read -r f; do lean -j 1 -o "${f%.lean}.olean" "$f" || exit 1; done < BUILD-ORDER-CONCRETE-LATTICE-HILBERT-NORM.txt; lean AuditLiebActualFullR67.lean'
```


## Actual AC Harriman determinant and finite chamber gluing

Twenty-two further proof sources and 88 distinct native axiom checks. The actual marginal CDF and its derivative vary uniformly under strong L² convergence of the one-dimensional root and derivative. The normalized Harriman orbitals, their literal differentiated terms, finite product, and determinant and each differentiated column are strongly continuous at positive mass. The AC interval-representative theorem removes the earlier assumption of everywhere classical differentiability.

The literal determinant phase matrix with one column subtracted yields a quantitative wall-quotient L² bound from the marginal derivative energy, including the countable square-summed family. The smooth regularized sign derivative contribution disappears strongly in L². Actual smooth compactly supported tests are closed under multiplication by the regularized sign of a linear wall, with their actual product derivative. Strong weak-pairing closure proves the actual gradient and L²/gradient energy identities for the sign of the product of finitely many linear walls. No separate chamber trace-isometry hypothesis is imposed.

The AC representative and its strong weak derivative must still be realized from the physical Hilbert-valued slice. Physical arbitrary-Sobolev orbital/tensor weak gradient membership, physical wall-null/locality and quotient inputs for the full configuration family, the Dirichlet ideal, diagonal Poincare–Hardy and complete jointly continuous sewing lift remain explicit. These checks are not a fully formalized proof of Theorem 1 or all of Lemma 3.

[Native audit](native-audit-AC-harriman-chamber-gluing.json) · [Build order](BUILD-ORDER-AC-HARRIMAN-CHAMBER-GLUING.txt)

After replaying the preceding packages, run:

```sh
lake env sh -c 'set -e; export LEAN_PATH="$PWD:$LEAN_PATH"; while IFS= read -r f; do lean -j 1 -o "${f%.lean}.olean" "$f" || exit 1; done < BUILD-ORDER-AC-HARRIMAN-CHAMBER-GLUING.txt; lean AuditLiebActualCoreR89.lean'
```

## Actual complex Hilbert-valued one-coordinate marginal and strong continuity

Eighteen further checked proof modules with 59 distinct named native axiom checks. The first ten construct the actual scalar AC representative from strong Sobolev approximants, derive genuine zero-set locality and the real scalar product-wavefield marginal. The next eight extend the physical product-fibre analysis to arbitrary Hilbert-valued wavefunctions and explicitly realify complex Hilbert values. No ambient Hilbert separability is assumed: locality uses a separable essential range obtained from strong measurability.

For the true product-space wavefunction and its coordinate derivative, Fubini identifies the L² fibre norm and all differences with exact integrals. Compact smooth wavefield derivatives become actual L²-fibre derivatives by a dominated squared difference-quotient argument. The actual nonnegative square-root marginal has a continuous AC representative, the gradient ratio of the real part of the complex inner product, exact mass and the kinetic bound. For physical product values and coordinate derivatives converging strongly L², both the actual marginal and gradient converge strongly L², and the one-coordinate AC representatives converge uniformly on the real line. The compact-smooth strong Sobolev approximation is explicit input.

The theorem at this stage retains a single real coordinate; assembling all retained spatial coordinates into the full physical marginal, physical weak-gradient approximation/zero trace, full arbitrary tensor derivative realization, and the joint density lift T are not claimed here.

[Native audit](native-audit-complex-Hilbert-marginal-strong-continuity.json) · [Build order](BUILD-ORDER-COMPLEX-HILBERT-MARGINAL-STRONG-CONTINUITY.txt)

After replaying preceding packages, run:

```sh
lake env sh -c 'set -e; export LEAN_PATH="$PWD:$LEAN_PATH"; while IFS= read -r f; do lean -j 1 -o "${f%.lean}.olean" "$f" || exit 1; done < BUILD-ORDER-COMPLEX-HILBERT-MARGINAL-STRONG-CONTINUITY.txt; lean AuditLiebActualR1011.lean'
```

## Actual full retained Euclidean complex root marginal and weak Sobolev continuity

Sixteen further checked proof modules with 38 distinct named native axiom checks. This upgrade removes the single-retained-coordinate limitation of the preceding package. The actual common Fubini subsequence of a physical strong smooth approximation yields the value and coordinate derivative slices; the actual Lebesgue coordinate insertion/removal and product association preserve measure. Actual compact smooth scalar tests restrict to true one-coordinate tests. Integration by parts, removal of the actual Hilbert norm regularization and strong convergence yield the full retained-variable directional weak derivative. All actual Cartesian directions and the actual C∞ compact test Fréchet derivatives are connected, with exact mass and total kinetic inequality. The original complex Hilbert-valued case has the real-part inner-product derivative formula.

Actual full L² wavefunction fibres and each coordinate jet are derived from the product field. Slice locality, measurable norm versions, and the full product measure give genuine full retained-space zero-set locality of each physical coordinate jet. Strong physical L² values and all retained coordinate derivatives therefore give strong L² square-root density and every actual gradient ratio. The sum of all squared gradient errors and the value error tends to zero; the complete literal scalar L² weak Sobolev graph of compact smooth physical tests contains the density and its jets and has this strong continuity.

Ordinary physical strong compact-smooth approximation of the original wavefunction and its jets is explicit input. This establishes the full forward retained-space weak Sobolev density-map continuity, not the original inverse lifting T. The Dirichlet zero-trace/ideal characterization, remaining tensor and weighted product weak realizations, and diagonal Poincare/Hardy remain separate.

[Native audit](native-audit-full-complex-marginal-weak-H1-strong.json) · [Build order](BUILD-ORDER-FULL-COMPLEX-MARGINAL-WEAK-H1-STRONG.txt)

After replaying preceding packages, run:

```sh
lake env sh -c 'set -e; export LEAN_PATH="$PWD:$LEAN_PATH"; while IFS= read -r f; do lean -j 1 -o "${f%.lean}.olean" "$f" || exit 1; done < BUILD-ORDER-FULL-COMPLEX-MARGINAL-WEAK-H1-STRONG.txt; lean AuditLiebActualR1213.lean'
```

## Actual Cartesian Harriman determinant and finite-headed signed filler

This supplement adds 18 native kernel-checked Lean proof sources and 76 distinct named audit statements. The literal original normalized Harriman determinant and its changed-column derivatives are realized on the full Cartesian configuration by genuine particle/coordinate measure splits, exact product and determinant differentiation, compact-C1 orbital approximation, and strong L² convergence. The real and imaginary weak tests are actual physical tests. The literal centered phase gives real determinant values; the structural normalized factor is the manuscript's factor, not an independent unconditional claim of normalization.

The original real finite-headed pure filler is the sign of the product of first-coordinate particle differences times the square root of the sum of real determinant squares. Each physical distinct-particle wall is Lebesgue null and the wall quotient square is genuinely integrable for each actual determinant; the Hilbert norm chain rule and finite chamber gluing produce the physical weak graph with exact L² and bounded gradient energies. Positive-mass components carry explicit real Sobolev compact-C1 approximation and AC projected marginal inputs of the stated masses; zero components may be inserted. This is not yet the countable limit, full original-domain H¹₀/ideal property, or joint inverse lifting of Theorem 1.

[Native audit](native-audit-actual-harriman-finite-signed-filler.json) · [Build order](BUILD-ORDER-ACTUAL-HARRIMAN-FINITE-SIGNED-FILLER.txt)

After replaying the preceding packages, run:

```sh
lake env sh -c 'set -e; export LEAN_PATH="$PWD:$LEAN_PATH"; while IFS= read -r f; do lean -j 1 -o "${f%.lean}.olean" "$f" || exit 1; done < BUILD-ORDER-ACTUAL-HARRIMAN-FINITE-SIGNED-FILLER.txt; lean AuditLiebActualR1415.lean'
```


## Actual countable lattice-Harriman filler: physical weak existence and kinetic bound

Sixteen further proof sources and 58 distinct named audit checks pass the native Lean kernel (Lean 4.24.0 and pinned Mathlib). Actual countable signed square-root/weak-graph gluing, exact one-particle density, thin-tube support and permutation antisymmetry are connected to the literal normalized Harriman components. Full changed-column kinetic integration, Cartesian AC projected root and orbital bounds are given on the true configuration domain. The genuine reindexed smooth integer-lattice square partition and coordinate jet budgets act on a real compact-C1 strongly approximable root, with zero-mass cells discarded and finite mass/energy partial sums implying actual countable summability.

The endpoint `actual_physical_Harriman_lattice_filler_weak` constructs a real physical weak-gradient filler with density equal to the input root squared, pointwise antisymmetry, pointwise zero outside the thin tube, and a uniform bound of the manuscript form C_{d,N}(∑∫|df_j|²+ell⁻²∫|f|²), for every positive ell. The bound needs no hypothetical localized marginal, cell energy, or infinite summability assumption. The input compact-C1 strong Sobolev approximation, identification with the physical Dirichlet ideal H1₀, spin/zero extension, joint strong continuity of the chosen filler family and subsequent full nonlinear lifting in Theorem 1 remain separate. This is not a claim that full Lemma 3 or Theorem 1 has been formalized.

[Native audit](native-audit-actual-countable-lattice-filler.json) · [Build order](BUILD-ORDER-ACTUAL-COUNTABLE-LATTICE-FILLER.txt)

After replaying preceding packages, run:

```sh
lake env sh -c 'set -e; export LEAN_PATH="$PWD:$LEAN_PATH"; while IFS= read -r f; do lean -j 1 -o "${f%.lean}.olean" "$f" || exit 1; done < BUILD-ORDER-ACTUAL-COUNTABLE-LATTICE-FILLER.txt; lean AuditLiebActualR1617.lean'
```


## Canonical lattice-Harriman filler: joint strong continuity (whole-Euclidean scalar core)

Fourteen further proof sources and 36 distinct named checks pass the native Lean kernel (Lean 4.24.0 and pinned Mathlib). The same defined canonical filler for this manuscript's Lemma 3 now has the exact physical weak graph, marginal density equal to the input root squared, pointwise particle alternation and thin-tube support, and uniform inverse-square kinetic bound, with actual joint strong convergence of values and every Cartesian jet. The literal localized root gradients vary strongly under changes of positive scale; the actual AC projected marginal and normalized physical Slater map handle both positive and zero cell mass. Actual Mathlib Hilbert ℓ² fields, exact energy identities, derived zero-set locality, and uniform spatial tail estimates close the countable strong limit. The endpoint `actual_canonical_filler_positive_radius_continuity` applies to all positive radius sequences with a positive limit, without requiring an extra uniform initial lower bound.

These checks formalize the whole-Euclidean scalar antisymmetric core relative to the explicit compact-C1 strongly approximable input root/jet data, not the arbitrary-open-domain physical H1₀ condition, spin embedding or full density inverse lift. There is no claim at zero limiting radius. Independent proof-to-text and exact source/log evidence review passed; independent native replay was not repeated.

[Native audit](native-audit-canonical-lattice-filler-joint-continuity.json) · [Build order](BUILD-ORDER-CANONICAL-LATTICE-FILLER-JOINT-CONTINUITY.txt)

After replaying preceding packages, run:

```sh
lake env sh -c 'set -e; export LEAN_PATH="$PWD:$LEAN_PATH"; while IFS= read -r f; do lean -j 1 -o "${f%.lean}.olean" "$f" || exit 1; done < BUILD-ORDER-CANONICAL-LATTICE-FILLER-JOINT-CONTINUITY.txt; lean AuditLiebActualR18.lean'
```


## Actual smooth Dirichlet canonical filler and finite-spin physical tube

Twenty-two further proof sources and 99 distinct named checks pass the native Lean kernel. The same canonical scalar filler now has compact-C∞ approximants inside the product of an arbitrary open domain Ω, with strong convergence of values and all Cartesian jets, from the corresponding supported root approximation. This uses literal bump convolution and differentiating under the integral. The actual finite spin PiL² Hilbert fibre, all-one projection, isometric scalar embedding and Fubini marginal give exact cut-and-sewn density and normalization. The physical cut has an explicit smooth angle of R²/ell², exact plateaux, permutation invariance, a coordinate derivative bound of order 1/ell and zero outside the tube. Actual retained, removed and deficit jets have the compact-C∞ strong Dirichlet graph, and the updated residual identity follows.

The final sewn graph assumes the supplied supported residual-root graph and density identity. The general weighted-product Lemma 4, relative-ball Poincaré, shrinking-tube estimates, arbitrary residual-root construction and joint full inverse lift and associated topological conclusions remain outside this scope. Independent proof-to-text and pinned source/log reviews passed; independent native replay was not repeated.

[Native audit](native-audit-smooth-dirichlet-finite-spin-tube.json) · [Build order](BUILD-ORDER-SMOOTH-DIRICHLET-FINITE-SPIN-TUBE.txt)

After replaying preceding packages, run:

```sh
lake env sh -c 'set -e; export LEAN_PATH="$PWD:$LEAN_PATH"; while IFS= read -r f; do lean -j 1 -o "${f%.lean}.olean" "$f" || exit 1; done < BUILD-ORDER-SMOOTH-DIRICHLET-FINITE-SPIN-TUBE.txt; lean AuditLiebActualR19202122.lean'
```

### Constructed residual and physical shrinking endpoint

Construct the actual residual root A from the removed spin field and old supported root W0: physical head/tail Fubini and Cartesian fibre jets, singleton particle equivalence, Hilbert norm graph, sqrt(N+1) normalization, two-root norm, exact residual density identity a.e., mass and kinetic bound. The same canonical filler at fixed positive radius gives the exact normalized sewn smooth Dirichlet graph.

For at least two particles the physical zero-radius set has measure zero. With the actual shrinking tube cutoff, the removed and deficit fields have value costs at most the projected tube mass M; Cartesian jet costs are bounded by twice the localized projected jet cost plus twice the squared C/ell multiplier cost. Strong graph convergence and the null wall imply unscaled tube costs vanish. If separately M/ell²→0 and the old residual mass and gradient have the stated smallness, the actual constructed root and same canonical filler give exact target density, normalization and strong convergence of values and every Cartesian jet.

The strong endpoint remains conditional on the old supported residual root W0, its exact old density identity and scaled mass and gradient smallness, normalized target mass, unit filler vector, and scaled projected tube mass M/ell²→0. The latter is not supplied by unscaled dominated convergence. The physical mean-zero fermionic tube Poincare estimate (5) or bosonic Hardy (6), weighted Lemma 4 and full inverse lifting continuity remain external. Retained exchange symmetry is not inferred merely from the spin graph. The constructed scalar residual root realizes the Hilbert norm a.e.; no pointwise nonnegativity of an arbitrary representative is asserted. For the closed tube R≤2ell, an open-radius estimate at twice ell accommodates the boundary with a fixed factor. Original manuscript particle count is reindexed as N+1.

Twelve new proof modules, 47 distinct named declarations; native Lean 4.24.0 with pinned Mathlib, standard axioms only. Replay the previous providers, then [`BUILD-ORDER-CONSTRUCTED-RESIDUAL-SHRINKING-ENDPOINT.txt`](BUILD-ORDER-CONSTRUCTED-RESIDUAL-SHRINKING-ENDPOINT.txt)`; exact audit pins and declarations: [`native-audit-constructed-residual-shrinking-endpoint.json`](native-audit-constructed-residual-shrinking-endpoint.json). The review independently checked the mathematical scope and archived native evidence; it did not rerun Lean.

### Actual fermionic relative-tube Poincaré and strong endpoint

Literal physical relative-tube Poincare (manuscript Eq. (5)) using first two particle coordinate reflections: for each relative pair parameter t, actual Hilbert FTC and localized Cauchy–Schwarz; exact Lebesgue Haar shear t,c and physical coordinate chart; fixed center and exact radius squared base+2t²; exact symmetric interval; genuine coordinate exchange preserving measure and radius.

Continuous one-coordinate partials of the actual Sobolev graph give the relative-line derivative by two-segment mean value. Actual compact support, Fubini, and local squared cost. Telescoping individual coordinate exchanges gives the full particle transposition, with dimension-dependent constant. Strong Sobolev graph limit without enforcing oddness on approximants. For actual odd field, tube energy ≤16ℓ²(2^(d+1)−1) times sum of localized Cartesian jet energy on the first two particles, d+1 being the reindexed spatial dimension.

For simultaneous position-spin exchange sign minus, projection to actual all-one spin channel gives oddness. The separately required scaled projected tube mass M/ℓ²→0 now follows from actual projected strong jet convergence and null wall. Final exact sewn normalized physical strong endpoint with old residual data, no hScale premise. The estimate on the closed tube is stronger than the open-radius bound in the manuscript.

No claim of full Theorem 1, inverse lifting continuity, or arbitrary retained exchange statistics. Inputs include actual fermionic simultaneous exchange, zero-extended smooth Dirichlet graph, old supported residual root W0 and exact old density identity, W0 scaled mass and gradient smallness, normalized target mass and unit direction. Lemma 4 weighted construction joint strong continuity and old residual identity establishment remain. Bosonic Hardy not asserted. Root and wavefunction representatives are a.e. scoped.

Thirteen new proof modules, 49 distinct named declarations; native Lean 4.24.0 with pinned Mathlib, standard axioms only. Replay the previous providers, then [`BUILD-ORDER-FERMIONIC-RELATIVE-TUBE-POINCARE.txt`](BUILD-ORDER-FERMIONIC-RELATIVE-TUBE-POINCARE.txt)`; exact audit pins and declarations: [`native-audit-fermionic-relative-tube-poincare.json`](native-audit-fermionic-relative-tube-poincare.json). Independent mathematical scope and archived native evidence review passed, without independent recompilation.

### Constructed old residual, Eq. (4), and mass-scaled strong sewing

Literal physical Eq. (4) using the actual canonical finite-spin PiLp 2 fibre, actual tail-bit components with first bit zero, physical Fubini and finite sum, supported physical density roots and finite Hilbert norm closure. Construct old W0 as the norm of b and nonzero tail-bit marginal roots, yielding exact squared residual density a.e., mass identity, and genuine kinetic bound.

Physical measure-preserving particle permutation from actual Haar product, transport weighted coordinates, finite all-kept mass deficit, equal-mass original density relation and actual slack b identity; obtain W0 mass ≤(N+1)∫b² and O(E) under original δ=min(1/2,sqrt E). With ell=sqrt(sqrt E), scaled old residual mass vanishes. Gradient vanishes given original supported b and nonzero component jet convergence.

Actual all-kept symmetric product preserves simultaneous position-spin exchange with unit sign; finite spin relabel preserves Hilbert norm. Combine with R25 actual Eq5 and normalized physical sewing to obtain actual constructed W0 and A and strong value/all jet endpoint, no assumptions supplying old W0/identity/mass/gradient or scaled projected tube mass. The remaining convergence conditions are explicitly on actual Lemma4 slack graphs and b.

Original Lemma4 weighted product realization and joint strong continuity of all U_alpha, b, their graph jets, and positive-radius inverse lift continuity remain external. Actual old W0 construction assumes these graphs and their stated convergence, not arbitrary graph completeness or the full theorem. Inputs nonnegative measurable r and a, L², exact density and equal normalized mass, simultaneous particle-spin law with unit signs and minus for first transposition, E>0 tends zero with L² distance ≤E, target, original input and unit filler. Only exact density normalized strong diagonal graph conclusion, not universal exchange symmetry of sewn output or general H1 lifting/retraction.

Ten new proof modules, 20 distinct named declarations; native Lean 4.24.0 with pinned Mathlib, standard axioms only. Replay the previous providers, then [`BUILD-ORDER-OLD-RESIDUAL-EQ4-MASS-SEWN-ENDPOINT.txt`](BUILD-ORDER-OLD-RESIDUAL-EQ4-MASS-SEWN-ENDPOINT.txt)`; exact audit pins and declarations: [`native-audit-old-residual-eq4-mass-sewn-endpoint.json`](native-audit-old-residual-eq4-mass-sewn-endpoint.json). Independent mathematical scope and archived native evidence review passed, without independent recompilation.

### Actual B root Dirichlet graph and diagonal energy

Actual globally smooth positive-part approximation t*Real.smoothTransition(t/ε), exact outside transition and globally uniform derivative bounds. Construct bε=√(δ²s²+c² smoothPosε(s²−r²)+ε²)−ε, smooth for all signed approximating roots. Prove actual scalar bound 0≤bε≤|s|, global Lipschitz derivative bounds at each fixed δ>0, value and coefficient pointwise limits to literal manuscript b and branch derivatives including nodes.

Actual physical compact-C1 root graph for signed pair functions, using genuine L² value and bounded signed derivative multipliers with common almost everywhere subsequences; compact support union; exact Cartesian chain rule. Instantiate bε, then remove smooth regularization in values and all Cartesian jets using strong Dirichlet graph closure and actual measurable representatives. Construct manuscript b and actual literal branch jet, including s=0 locality and positive slack. Thus for nonnegative supported input r,s scalar root graphs b graph no longer external.

At E>0→0, δ=min(1/2,sqrt E), the actual b root sequence has ∫b²≤(M+2sqrt M)E and its true gradient energy tends zero, by same manuscript estimate and actual scalar strong L² uniform energy bounds, zero-set locality, subsequence criterion and branch identity. This supplies the b graph, mass, and vanishing gradient premises of R26 under the explicit root data.

Joint positive-slack continuity of this actual b graph across r=s interface and all literal U_alpha weighted product realization/continuity, full inverse and all-states lifting remain external. Input r,s nonnegative measurable supported scalar root graphs (including actual approximants), positive fixed slack and explicit data for diagonal E→0: equal limiting root strong values/Cartesian jets, target mass M, L² difference ≤E and each coordinate derivative difference ≤E. No claim arbitrary input normalization without given data, no bosonic completion or new theorem paper.

Sixteen new proof modules, 32 distinct named declarations; native Lean 4.24.0 with pinned Mathlib and standard axioms only. Replay the previous providers, then [`BUILD-ORDER-ACTUAL-B-DIRICHLET-ROOT-DIAGONAL-STRONG.txt`](BUILD-ORDER-ACTUAL-B-DIRICHLET-ROOT-DIAGONAL-STRONG.txt); exact audit pins and declarations: [`native-audit-actual-B-dirichlet-root-diagonal-strong.json`](native-audit-actual-B-dirichlet-root-diagonal-strong.json). Independent mathematical scope and archived native evidence review passed, without independent recompilation. This supplement does not assume or invoke the full inverse lift or R26 composition as an unconditional theorem.

### Actual density-weighted product strong limits

Actual physical density-weighted derivative term D/r times Ψ, exact L² energy from physical Haar product and given density root r (with ordinary nodal convention), arbitrary particle via signed spin permutation; safe upper bound when D does not vanish at density nodes.

Normalize the actual physical Lp tail fibre, not a hypothetical unit field. Derive density norm, bounded direction and exact strong configuration-to-fibre energy. Weighted product fibre represents D times this bounded direction a.e. Strong L² of D/r times Ψ at varying root/Ψ/D follows by actual subsequence and measurable bounded direction, with common signed exchange law transferring the difference to any particle.

Actual density-node locality via Fubini zero slice proves Ψ and every actual Cartesian graph jet vanish at all corresponding particle nodes. Quasi-measure-preserving projections transport a.e. scalar coefficient limits simultaneously. Physical finite products and omitted-slot products then have strong value and candidate-jet limits, under the explicit input scalar factor and weighted derivative numerator limits and L² conditions.

The last theorem proves strong convergence of the literal two-term candidate jet, not yet actual graph realization of the products. Input nonnegative measurable r and density law, common signed simultaneous spin exchange, strong Ψ/jet, bounded measurable factors with a.e. limits on positive density, measurable weighted numerator D ∈ L², strong D and nodal zero. Further steps must realize actual theta/h scalar factors/weighted derivatives and show compact-domain product graph, remove their conditional limits, finish joint positive-slack b and complete Lemma4/whole lift.

**Limitations.** The limiting numerator node condition is essential. For a single particle, take nonnegative disjointly supported smooth Ψ0 and φ, and normalize Ψn=Ψ0+φ/n. On a set contained in φ>0, take fixed nonzero D supported there. With rn=|Ψn|, the weighted field (D/rn)Ψn equals D there for every n, whereas the limiting weighted field equals zero. Thus one may not omit the limiting node-zero condition.

For a fixed smooth Ψ nonzero near x1=0 and a measurable factor a=1_{x1>0}, taking D=0 yields the trivial strong limit of the two-term candidate jet. Nevertheless aΨ jumps across x1=0 and is not H1. Thus candidate jet strong convergence alone does not prove an actual weak derivative or physical Dirichlet graph.

Ten new proof modules, 21 distinct named declarations; native Lean 4.24.0 with pinned Mathlib and standard axioms only. Replay previous providers, then [`BUILD-ORDER-ACTUAL-DENSITY-WEIGHTED-PRODUCT-STRONG.txt`](BUILD-ORDER-ACTUAL-DENSITY-WEIGHTED-PRODUCT-STRONG.txt); exact source pins and audits: [`native-audit-actual-density-weighted-product-strong.json`](native-audit-actual-density-weighted-product-strong.json). Independent mathematical scope and archived native evidence review passed, without independent recompilation.

### Actual joint positive-slack B graph and U candidate jets

Actual equality-set locality of weak scalar root jets via physical singleton configuration subtraction and actual Sobolev graph. Literal min Cartesian jet selection is L², vanishes at min nodes, converges strongly at the switching interface (actual equality locality).

Positive-slack b value strong convergence by actual bounded b/s multiplication; original b jet formula with min derivative agrees a.e. with the graph constructed in R27, including equal roots and zero s. Thus actual B Dirichlet graph is jointly strongly continuous in value and every Cartesian jet under actual supported nonnegative input root graph strong convergence and slack bounded below by ε>0. No standalone pointwise convergence assumption: a.e. subsequences are derived from L² root convergence.

Define actual weighted theta/H derivative numerators r∂θ and r∂h using literal min derivative and coefficient, show measurable L² and node zero, derive their strong limits at positive slack from true input root jets. Insert exact scalar θ/h and numerator labels into R28 physical product candidate jets. For every binary α, literal whole-configuration product and its Cartesian candidate jet jointly strongly converge under actual strong root values/jets and original wavefunction values/jets, density law, common signed exchange; no hypothetical independent min jet or numerator convergence remains.

Actual product graph realization (proving the candidate jet equals a genuine physical supported Dirichlet/Sobolev derivative for arbitrary input roots) is not established here. Joint Uα statement is positive slack bounded below with actual strong root and wavefunction graph inputs; vanishing-slack scaled estimate and complete Lemma4, full inverse and unrestricted Theorem1 still not claimed.

**Limitation.** Unweighted factors need not converge on limiting density nodes: on φ>0 with r_n=s_n=φ/n, fixed positive δ<1, theta_n=√(1−δ²) and h_n=δ while the limiting node has theta=0 and h=1. The actual wavefunction and weighted numerator node locality, not unweighted scalar convergence, is decisive. No candidate derivative field is asserted to be a weak derivative until physical graph realization.

Nine new proof modules, 14 distinct named declarations; native Lean 4.24.0 with pinned Mathlib and standard axioms only. Replay previous providers, then [`BUILD-ORDER-ACTUAL-JOINT-POSITIVE-SLACK-B-AND-U-JETS.txt`](BUILD-ORDER-ACTUAL-JOINT-POSITIVE-SLACK-B-AND-U-JETS.txt); exact source pins and audits: [`native-audit-actual-joint-positive-slack-B-and-U-jets.json`](native-audit-actual-joint-positive-slack-B-and-U-jets.json). Independent mathematical scope and archived native evidence review passed, without independent recompilation.

### Actual physical weak one-slot multiplier graph

Actual bounded varying continuous-linear operators preserve strong L². Construct the supported physical compact-C1 graph for a genuine C¹ map T with continuous bounded derivative and T(0)=0, using actual chain rule and convergence, not hypothetical weak chain rule. Smooth Hilbert truncation Tε(u)=u/sqrt(1+ε||u||²) has genuine continuous derivative with global norm ≤2 and value bounded by ε^{-1/2}; actual Dirichlet graph exists, and its values and all Cartesian jets converge strongly to original as ε→0.

Actual compact spatial cutoff from finite product of explicit smooth plateau bumps, actual compact boxes and exact physical coordinate derivative, genuine uniform O(1/R) jet bound via compact support; supported Dirichlet graph and strong removal for R→∞. For a bounded compact physical field, multiplying by scalar L² function at any physical slot has genuine Fubini/tail box volume bound; the corresponding term is strong under scalar L² convergence, without permutation symmetry of the currently multiplied field or preservation of the original density by approximants.

Actual one-slot smooth factor product graph and its exact coordinate derivative, then strong graph closure for bounded compact physical fields given bounded smooth approximants q_n to actual q and strong scalar L² derivative limit dq. Remove compact and bounded truncations while preserving the genuinely square-integrable weighted derivative term, through the actual saturation/spatial truncation scalar multiples. Final actual_weak_slot_multiplier_graph realizes the product and product-rule jet in the supported physical Dirichlet graph for arbitrary input F under stated scalar approximant and weighted derivative data. This is a genuine graph result, not only candidate field convergence.

R30 has not yet supplied the specific scalar θ/h regularized approximants or their derivative limit and weighted integrability in the original density problem. The theorem assumes bounded scalar q_n, a.e. q_n→q, continuous Cartesian jets bounded separately for each n, ordinary scalar L² derivative convergence, and physical weighted derivative MemLp; cannot apply to discontinuities or arbitrary merely measurable factors. Actual all-slot Uα graph from the literal regularized θ/h, removal as denominator ε→0, and vanishing-slack diagonal estimates, whole Lemma4/full inverse remain.

Twelve new proof modules, 35 distinct named declarations; native Lean 4.24.0 with pinned Mathlib and standard axioms only. Replay previous providers, then [`BUILD-ORDER-ACTUAL-PHYSICAL-WEAK-SLOT-GRAPH.txt`](BUILD-ORDER-ACTUAL-PHYSICAL-WEAK-SLOT-GRAPH.txt); exact source pins and audits: [`native-audit-actual-physical-weak-slot-graph.json`](native-audit-actual-physical-weak-slot-graph.json). Independent mathematical scope and archived native evidence review passed, without independent recompilation.

### Actual unregularized all-slot graph at positive slack (R31)

Fourteen actual native Lean proof modules, with 29 distinct checked names, realize the literal original all-slot products and their Cartesian weak jets. A smooth, signed-input-safe positive-part/minimum regularization gives the actual theta and h multipliers. The original density identity bounds each given weighted derivative on all slots; the smooth supported product graphs have exact derivatives. Simultaneously remove denominator and smooth-min regularization at fixed positive slack, using weighted coefficient bounds, nodal locality, and strong graph closure. The resulting `actual_unregularized_all_slot_graph` verifies the original products; `actual_all_slot_joint_Dirichlet_graph` verifies joint strong values and every physical Cartesian weak jet at positive limiting slack.

The inputs are the stated compact-C1-approximable supported wavefunction and root graphs, nonnegative roots, exact density law and common signed position-spin permutation. This is not a claim that an arbitrary H1_0 representative is already realized in that interface. It does not treat vanishing slack at the diagonal or prove the full inverse-density lift. A separate independent mathematical and source/receipt review passed; it inspected actual native evidence, not an independent replay.

Replay all previous build orders, then [BUILD-ORDER-ACTUAL-UNREGULARIZED-ALL-SLOT-GRAPH.txt](BUILD-ORDER-ACTUAL-UNREGULARIZED-ALL-SLOT-GRAPH.txt). Native evidence and scope: [native-audit-actual-unregularized-all-slot-graph.json](native-audit-actual-unregularized-all-slot-graph.json).

### Actual slack energy and vanishing-slack diagonal graph (R32)

Nine actual native Lean proof modules with 23 distinct checked names establish the manuscript's literal root-based energy E. It is jointly continuous in the physical root and all Cartesian weak jets, zero exactly for equal a.e. root values. The weighted vector bounds are ||Dtheta||₂ ≤ E and ||Dh||₂ ≤ E/delta, using genuine L² and finite Euclidean Minkowski without dimension loss. No global unweighted derivative bound is claimed.

For off-diagonal input sequences approaching the diagonal, the actual choice delta = min(1/2, sqrt E), radius E^(1/4), together with the R31 graph yields strong physical value and every Cartesian weak jet limit for each binary product U_alpha. The all-theta product tends to the original wave graph, every other word tends to zero. The actual scalar b (not the configuration tube field B) is a supported root graph, with mass ≤ (M+2 sqrt M)E, scaled mass tending to zero and gradient energy tending to zero.

Exact source density and common signed exchange, nonnegative roots, supported compact-C1-approximable physical graphs, and prescribed target mass remain explicit inputs. The full W0/tube/filler assembly and a single joint continuous inverse are not stated in this package. Independent mathematical and source/receipt review passed, inspecting author-native evidence rather than independently replaying it.

Replay earlier build orders including R31, then [BUILD-ORDER-ACTUAL-SLACK-ENERGY-VANISHING-DIAGONAL.txt](BUILD-ORDER-ACTUAL-SLACK-ENERGY-VANISHING-DIAGONAL.txt). Native evidence and scope: [native-audit-actual-slack-energy-vanishing-diagonal.json](native-audit-actual-slack-energy-vanishing-diagonal.json).

### Actual diagonal sewing with full simultaneous fermionic exchange (R33)

Four actual native Lean proof modules, with ten distinct named checks, join the exact kept-head tail-word graphs to the physical old residual, thin-tube spin removal, new residual and signed canonical lattice filler. For every eligible off-diagonal sequence approaching the diagonal, the constructed smooth-approximable Dirichlet graph has exact target density, unit normalization and converges strongly to the original wave in value and every Cartesian weak jet. The full simultaneous particle-spin permutation law (not just the first transposition used in the shrinking Poincare estimate) follows from invariance of the kept product and tube angle and the signed filler.

The theorem uses genuine compact-C1-approximable supported scalar root and physical finite-spin graph inputs, nonnegative roots, source density and source/target mass, true signed exchange and a unit filler fibre vector. It gives an actual sewn graph for each eligible sequence; it does not yet establish a single choice-independent map with joint positive-slack and mixed-branch continuity, nor the general H1_0 representation or full inverse theorem. Independent mathematical/source review passed, inspecting the author's native receipts without independently rerunning Lean.

Replay earlier build orders including R32, then [BUILD-ORDER-ACTUAL-DIAGONAL-SEWING-FULL-EXCHANGE.txt](BUILD-ORDER-ACTUAL-DIAGONAL-SEWING-FULL-EXCHANGE.txt). Native evidence and scope: [native-audit-actual-diagonal-sewing-full-exchange.json](native-audit-actual-diagonal-sewing-full-exchange.json).

### Actual canonical residual and joint sewing at positive slack (R34)

Fifteen native Lean proof modules, with 36 distinct named checks, establish actual normalized physical head-marginal roots and finite root norms, with full joint strong continuity of value and every Cartesian weak jet for any graph witness of the same nonnegative a.e. root formula. Equal squared root values give equal squared weak jets. Actual configuration wave values determine weak jet classes.

At positive limiting radius, the actual tube angle and its derivative coefficients converge and are uniformly bounded; the removed and retained physical configuration fields and all their weak jets converge strongly. The canonical new residual is the square root of the scalar b squared plus the densities of the nonzero kept-head tail words and the actual removed configuration field. The exact retained plus residual-square density identity is proved, and the nonnegative residual root has a supported graph and joint strong value and jet limit for arbitrary witnesses of that formula.

The endpoint combines the actual kept product, tube and signed lattice filler. It gives exact target density, unit normalization, full simultaneous position-spin alternating law, and genuine joint strong output value and weak jets for the same literal canonical positive-slack construction. Inputs explicitly include supported physical graphs, source density/exchange, target mass, fixed unit fibre vector, convergent scales with positive uniform lower bounds, and canonical residual witnesses. A single total E-defined map and mixed diagonal branch, the standard H1_0 closure bridge, and full topological consequences are not asserted in this package. Independent scoped mathematical/source review inspected the author's native receipts, not an independent compiler rerun.

Replay earlier build orders including R33, then [BUILD-ORDER-ACTUAL-CANONICAL-POSITIVE-JOINT-SEWING.txt](BUILD-ORDER-ACTUAL-CANONICAL-POSITIVE-JOINT-SEWING.txt). Native evidence and scope: [native-audit-actual-canonical-positive-joint-sewing.json](native-audit-actual-canonical-positive-joint-sewing.json).

### Canonical E-defined fermionic lift and mixed-branch strong continuity

The nine additional sources define one canonical lift on supported physical wave/root graphs, with the original literal positive-slack sewing and the diagonal identity. They verify the actual supported weak graph, prescribed density, normalization and full simultaneous particle-spin signed permutation. The same map is jointly sequentially strong in values and all Cartesian weak jets across positive, diagonal and mixed branches, invariant under a.e. input classes. The standard unrestricted H1_0 completion and topological consequences are not claimed here; bosonic and full-paper conclusions remain outside this package. All 27 named checks use only standard foundational axioms. See `BUILD-ORDER-SINGLE-E-DEFINED-CANONICAL-LIFT-FULL-CONTINUITY.txt` and `native-audit-single-E-defined-canonical-lift-full-continuity.json`.

### Fermionic lifting, openness, homotopy lifting, and contractible fibres

On the actual zero-extension smooth-test-completion H1_0 spaces, the R36 nine-source addition verifies the continuous forward square-root density map, one jointly continuous canonical lift with both exact identities in Theorem 1, openness and the homotopy lifting property for every parameter space. R37's fifteen additional sources prove the normalized density segment and strong deformation retraction onto each fibre, the closed actual Sobolev Hilbert subspace and its infinite dimension (using countably disjoint physical balls and genuine normalized alternating states), the explicit unilateral-shift contraction, and actual contractibility of the normalized fermionic state sphere and every fibre. The latter contraction is ordinary contractibility, not assumed basepoint-fixed. This establishes the **fermionic branch** in all positive spatial dimensions with N >= 2, finite positive spin multiplicity and a fixed unit auxiliary Hilbert direction, on nonempty open domains. It does not assert the bosonic branch, the one-particle case, a phase quotient, the separate whole-space weak-distribution equivalence, or an independently rerun compiler. The two parametric identities have an existing wave-state argument; the separate unconditional section statement is not exported in these two packages. All 114 new distinct named audits use only standard foundational axioms and the source-to-manuscript scopes were independently checked. Replay order: `BUILD-ORDER-ACTUAL-H1-ZERO-FERMION-THEOREM.txt`, then `BUILD-ORDER-ACTUAL-FERMION-FIBRE-CONTRACTIBILITY.txt`. See their corresponding native audit JSONs.

### Global fermionic section and surjectivity

The R38 supplement uses the actual nonempty-domain normalized state seed of the preceding fibre package to obtain an unconditional continuous global right inverse and surjectivity of the square-root-density map on the same physical H1_0 fermionic states. One additional source and three distinct named standard-axiom checks; see `BUILD-ORDER-ACTUAL-FERMION-GLOBAL-SECTION.txt` and `native-audit-actual-fermion-global-section.json`. No uniqueness or equivariance/trivialization claim.

### Actual relative-coordinate Hardy inequality for the symmetric branch

The R39 seven-source supplement establishes the manuscript's actual Hardy bound with relative dimension D = d(N−1) > 2, exact Cartesian centered-coordinate geometry and the original constant 4/(D−2)². Compact C¹ integration by parts and a regularized completed square extend by genuine strong Sobolev graph limits and Fatou to the unregularized inequality. Strong divided-field convergence and shrinking-tube control hold without an oddness or normalization assumption. This verifies the symmetric branch's Eq. (6) bottleneck; it is not a claim of optimality or the entire bosonic lifting theorem. All 29 distinct named checks have standard foundational axioms only. Independent mathematical/source evidence review inspected exact native receipts, not an independent compiler rerun. See `BUILD-ORDER-ACTUAL-RELATIVE-HARDY.txt` and `native-audit-actual-relative-Hardy.json`.

### Symmetric branch and the full two-statistics complex Hilbert endpoint

The R40–R44 packages add 26 distinct proof sources and 81 distinct named checks to the preceding actual relative-coordinate Hardy package. R40 constructs the same signed Harriman filler’s absolute value and its genuine Sobolev graph, preserving density, thin support, positive-radius continuity and nonincrease of kinetic cost; exact symmetric finite-spin sewing and shrinking-radius continuation use the Hardy estimate when d(N−1)>2. R41 exports one actual E-defined canonical symmetric lift with both branches, arbitrary mixed sequential strong continuity in all Cartesian value/jet classes, and a.e. input-class invariance. R42 transports it to the genuine zero-extension smooth-test-completion H¹₀ state and density classes, giving continuous forward p and jointly continuous T with p(T(Ψ,s))=s and T(Ψ,p(Ψ))=Ψ, openness and Hurewicz homotopy lifting for arbitrary parameter spaces. R43 constructs the actual complete symmetric Sobolev Hilbert subspace and infinitely many supported normalized states, contracts its sphere, and, for d(N−1)>2, proves strong deformation retraction onto each actual fibre, ordinary fibre contractibility, and a continuous global section and surjectivity. R44 exports `actual_complex_manuscript_main` for the original nonzero complete complex Hilbert auxiliary via norm-preserving realification and an actual fixed unit direction. On nonempty open domains, all finite positive spin multiplicities, N≥2, positive spatial dimensions: Theorem 1 and Corollary 2 for fermions, and for bosons when d(N−1)>2, on these actual standard H¹₀ completion classes. No separate whole-space weak-distribution H¹ equivalence, low-relative-dimension bosonic case, phase quotient or additional spin covariance is claimed. Independent scoped math/source/evidence review passed for all five increments. The author-native 33-module import graph’s 110 distinct named audit checks (R39–R44) use only standard foundational axioms; prior modules are not new counts, nor was the independent review a compiler rerun.

Replay, in order: `BUILD-ORDER-ACTUAL-BOSONIC-FILLER-SEWING-ENDPOINTS.txt`, `BUILD-ORDER-ACTUAL-SINGLE-BOSONIC-LIFT-MIXED-CONTINUITY.txt`, `BUILD-ORDER-ACTUAL-H1-BOSONIC-THEOREM.txt`, `BUILD-ORDER-ACTUAL-BOSON-FIBRE-CONTRACTIBILITY-SECTION.txt`, `BUILD-ORDER-ACTUAL-COMPLEX-MANUSCRIPT-BOTH-BRANCHES.txt`. Corresponding native audit evidence: `native-audit-actual-bosonic-filler-sewing-endpoints.json`, `native-audit-actual-single-bosonic-lift-mixed-continuity.json`, `native-audit-actual-h1-bosonic-theorem.json`, `native-audit-actual-boson-fibre-contractibility-section.json`, `native-audit-actual-complex-manuscript-both-branches.json`.

## Literal original Lemmas 3 and 4, and the whole-space weak Sobolev graph

Three independently reviewed increments (R45–R47) add twelve actual Mac-native proof source modules with 53 distinct named standard-axiom checks. Lemma 3 is directly exported for the zero-including nonnegative root cone, both statistics, jointly continuous positive-radius pure fillers, exact density and tube support, and a common kinetic bound. Lemma 4's actual all-word components, scalar slack and initial residual are directly exported as jointly continuous class maps, exact across all positive, diagonal and mixed sequences; the initial residual squared plus the kept density is exactly the target squared, with the original mass control. This is before the later tube repair and is distinct from its added residual.

The whole-space technical bridge now identifies the literal L² value and Cartesian weak-gradient graph (testing against genuine scalar compact smooth tests with Hilbert-valued Bochner identities) with the actual strong smooth-test completion. Convolution contracts and converges on arbitrary L² wave and jet fields, commutes with weak derivatives, and the expanding smooth cutoff constructs the required strong approximants. The converse is genuine integration by parts and strong L² passage. Over arbitrary domains the H¹₀ completion implies the whole-space distributional graph; no converse from exterior a.e. zero is asserted. Complex fibres are treated by realification, as in the prior manuscript umbrella. Independent reviewers inspected the exact mathematical/source/terminal evidence; they did not independently rerun Lean. The original paper and earlier proof modules are unchanged.

Replay in order: `BUILD-ORDER-ACTUAL-H1-PURE-FILLER-LEMMA3.txt`, `BUILD-ORDER-ACTUAL-LEMMA4-COMPONENTS-INITIAL-RESIDUAL.txt`, `BUILD-ORDER-ACTUAL-WHOLE-SPACE-WEAK-DISTRIBUTIONAL-H1-EQUIVALENCE.txt`. Exact audit records: `native-audit-actual-H1-pure-filler-Lemma3.json`, `native-audit-actual-Lemma4-components-initial-residual.json`, `native-audit-actual-whole-space-weak-distributional-H1-equivalence.json`.

## Weak-jet uniqueness and exact complex Sobolev energy (R48)

Three new author-native proof sources and ten distinct named standard-axiom checks, independently scoped. The actual wave L² class determines every weak Cartesian derivative, hence projection to wave class is injective for every supported Dirichlet graph. This is uniqueness, not strong convergence of jets from L² convergence alone. The literal norm-square integral plus the finite sum of derivative energies is the usual squared Sobolev norm and is quantitatively comparable with the product graph norm, with equivalence of strong convergence for arbitrary filters. The original complex Hilbert version is checked directly using realification without discarding complex coefficients: whole-space distributional iff, arbitrary supported H¹₀ graph implies the whole-space distributional graph. No arbitrary-domain converse from a.e. zero exterior is asserted. Independent read-only mathematical/source/terminal-evidence review passed; it was not a separate native rerun. Replay `BUILD-ORDER-ACTUAL-WEAK-JET-UNIQUENESS-COMPLEX-SOBOLEV-ENERGY.txt`; evidence `native-audit-actual-weak-jet-uniqueness-complex-Sobolev-energy.json`.
