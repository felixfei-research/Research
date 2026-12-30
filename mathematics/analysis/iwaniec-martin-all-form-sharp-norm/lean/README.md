# Complete Euclidean Hodge reflection sharp-norm theorem

The actual full theorem of the [original paper](../euclidean-hodge-reflection-sharp-norm.pdf) is independently kernel-verified, without additional analytic realization assumptions. For every dimension n ≥ 2, every real exponent 1 < p < ∞ and every nontrivial form degree, the actual real and complex coefficient Lp reflection operator has norm max(p−1, 1/(p−1)). Degrees zero and n are the negative and positive identity, respectively, each of norm one. The verified operators agree with the canonical L² Fourier multiplier on their natural intersections; degree restrictions and real/complex consistency are proved.

- [Complete original paper theorem](IwaniecActualHodgePaperMain.lean)
- [Statement and dependency crosswalk](PAPER-STATEMENT-CROSSWALK.json)
- [Independent native verification summary](native-audit-full-paper-main.json)
- [Full source build order](BUILD-ORDER-FULL-PAPER.txt)

The final package contains 191 source modules, including 69 newly written modules and 122 existing source modules independently rebuilt. New modules have 260 axiom-audit events (256 distinct statements); the old modules have 865 events (438 distinct statements) and are not new work. The complete main theorem has 179 project modules in its dependency closure. The only printed axioms are Lean's standard propext, Classical.choice and Quot.sound. The final 20-module increment was independently compiled from the exact signed 49-module prefix and the independently rebuilt old source baseline. The original manuscript and Agazzi et al. attribution are unchanged.

## Full source replay

The checked-in Lake lock pins Mathlib. Compile the sources in dependency order with the pinned toolchain, for example:

```sh
shasum -a 256 -c SHA256SUMS
lake exe cache get
lake env sh -c 'set -e; export LEAN_PATH="$PWD:$LEAN_PATH"; while IFS= read -r f; do lean -j 1 -o "${f%.lean}.olean" "$f" || exit 1; done < BUILD-ORDER-FULL-PAPER.txt'
```

The native audit used the pinned Mathlib source and objects, with all newly required Mathlib stock modules independently rebuilt. The command above is the portable source replay using the pinned cache. No compiled binaries are published with this package.

## Historical verification milestones (superseded as scope descriptions)

The following exact historical descriptions are retained for audit traceability. Their partial-scope limitations refer to those earlier verification waves, not to the now complete paper theorem.

# Periodic exterior gauge and contact

These Lean files check three components of §2 of the [paper](../euclidean-hodge-reflection-sharp-norm.pdf): the all-frequency periodic coclosed projection in exterior Fourier coordinates, contact from an even mollifier, and weak locality on measurable slack sets.

The files make the Hilbert-coordinate pairing, the contact test inputs, and the two L² convergence inputs explicit where needed. They do not prove the full Euclidean sharp-norm theorem.

## Replay

Run the following from this directory with Elan and the checked-in Lake lock:

```sh
shasum -a 256 -c SHA256SUMS
lake exe cache get
lake env lean -j 1 HodgeContact.lean
lake env lean -j 1 HodgeContactLocality.lean
lake env lean -j 1 PeriodicExteriorGauge.lean
```

Lean v4.24.0; Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. The 11 explicit
`#print axioms` checks use only `propext`, `Classical.choice`, and
`Quot.sound`.

## Actual weak constraint and exact div–curl envelope

The eleven additional proof sources and the combined 46-declaration
native audit verify the following parts of the manuscript.

- On actual (L^2) fields, the pointwise radius cap is strongly closed and
  convex; its Riesz image is weak-star compact. The actual weak test
  constraint is closed, convex and has a minimizing point. The orthogonal
  gauge preserves all specified weak exterior pairings. The two signed
  projected cutoff perturbations are admissible when their actual derivative
  and slack-cap conditions hold; they feed the even-mollifier contact theorem.
- For arbitrary real (p>2), the literal Hilbert envelope, exact sphere and
  optional-point maximum, integrals (3.3)–(3.5), signed Mellin Fubini and
  scalar Burkholder (3.6) yield the bounded measurable periodic (L^p)
  estimate (3.7) relative to the stated physical contact, angle and div–curl
  pairings. The bounded-measurable field endpoint derives the scalar
  integrability and joint measurability rather than assuming them.

The physical smooth torus test realization, exterior coefficient and
coclosed-range identifications, mollifier/cutoff derivative construction,
density/locality and angle in §2, and the Euclidean transference and lower
bound in §§4–5 remain separate. This does not claim the whole Euclidean
operator theorem has been formalized.

[Native audit](native-audit-section2-3.json) ·
[Build order](BUILD-ORDER-SECTION2-3.txt)

```sh
lake env sh -c 'set -e; export LEAN_PATH="$PWD:$LEAN_PATH"; while IFS= read -r f; do lean -j 1 -o "${f%.lean}.olean" "$f" || exit 1; done < BUILD-ORDER-SECTION2-3.txt; lean AuditIwaniecActualSection2And3.lean'
```

## Actual periodic contact and coclosed gauge

Twenty-three further proof modules and 92 named kernel checks establish genuine Haar torus translations, weak constraint preservation, even-averaged cap perturbations, actual periodic FTC integration by parts, and the limiting contact pairing. Actual Fourier uniqueness yields the residual's almost-everywhere vanishing on strict slack. The actual center-difference Hodge identity, Fourier-mode exterior nilpotence and totality then derive the coclosed identities from the actual weak orthogonal gauge and prove the original angle (2.3), relative to strong first-order L² derivative limits and the physical exterior coefficients.

The concrete localized smooth mollifier and uniform jet bounds, primitive smooth translation estimate, actual first-order derivative existence, weak derivative locality and physical exterior coefficient realization remain explicit interfaces. The Euclidean transference, sharp lower witness and duality in §§4–5 are not checked here. This is not an assertion of a fully formalized Euclidean theorem.

[Native audit](native-audit-periodic-contact-gauge.json) · [Build order](BUILD-ORDER-PERIODIC-CONTACT-GAUGE.txt)

After replaying the preceding section 2–3 package, run:

```sh
lake env sh -c 'set -e; export LEAN_PATH="$PWD:$LEAN_PATH"; while IFS= read -r f; do lean -j 1 -o "${f%.lean}.olean" "$f" || exit 1; done < BUILD-ORDER-PERIODIC-CONTACT-GAUGE.txt; lean AuditIwaniecActualR345.lean'
```

## Actual derivatives, concrete contact and angle

Seventeen further Lean proof modules with 61 separately named native axiom checks. The true centered Fourier difference bounds give strong L² derivative existence, the measurable zero-set locality yields exterior contact, and the actual centered div–curl pairing and invariant constant pairing are checked. The normalized even smooth product mollifier on the Haar torus now has exact mass and scale-independent L¹ derivative cost, genuine convolution/Bochner average equality, and shrinking support. The actual weak gauge projection commutes with translations, inheriting the original smooth primitive's translation estimates. The same projected minimizer's contact and angle follow without imposing the earlier independent mollifier and primitive bounds. The product kernel is supported in a shrinking cube; the fixed-dimensional radius scaling is harmless.

The physical exterior coefficients, minimizer/weak constraint input to the final contact theorem, complete §3 assembly and Euclidean sections 4–5 remain explicit. This does not assert the full Euclidean theorem.

[Native audit](native-audit-concrete-contact-angle.json) · [Build order](BUILD-ORDER-CONCRETE-CONTACT-ANGLE.txt)

After replaying the preceding packages, run:

```sh
lake env sh -c 'set -e; export LEAN_PATH="$PWD:$LEAN_PATH"; while IFS= read -r f; do lean -j 1 -o "${f%.lean}.olean" "$f" || exit 1; done < BUILD-ORDER-CONCRETE-CONTACT-ANGLE.txt; lean AuditIwaniecActualR67.lean'
```

## Actual all-exterior periodic and Euclidean potential upper bound

Seventeen further checked proof modules with 58 distinct named native axiom checks. The actual original periodic primitive produces its weak exterior representation, zero mean and div–curl pairing. The closed nonempty radius constraint produces the actual envelope competitor from the previously checked contact/angle. Signed insertion on the Euclidean coordinate-subset Hilbert basis and its true adjoint signed deletion give the physical exterior anticommutation and CAR, so the real all-exterior periodic norm estimate follows without abstract coefficient, projection or contact inputs.

For compact C¹ Euclidean primitives the actual continuous quotient periodization and seam derivatives, product Haar/fundamental cube integral equality, rescaling Jacobian and automatic common compact support establish the same sharp constant. The actual smooth compact cutoff multiplication, derivative product, polynomial annular error bound and Lebesgue dominated convergence now give the estimate for decaying noncompact primitives. A literal symmetric Hessian C² potential produces the exact/coexact pair whose sum is its negative Laplacian; the second sign of the coexact primitive gives the norm bound for its Hodge difference by p−1 times the negative-Laplacian input norm under the original far-field estimates.

The construction/physical identification of the scalar fundamental-solution convolution for arbitrary input f, with its C² Hessian, −ΔP=f and far-field estimates, remains explicit input. Complex realification, fixed-degree bookkeeping, operator extension/duality and sharp lower witness remain separate. This is not yet the full Euclidean operator theorem.

[Native audit](native-audit-euclidean-hodge-upper.json) · [Build order](BUILD-ORDER-EUCLIDEAN-HODGE-UPPER.txt)

After replaying the preceding packages, run:

```sh
lake env sh -c 'set -e; export LEAN_PATH="$PWD:$LEAN_PATH"; while IFS= read -r f; do lean -j 1 -o "${f%.lean}.olean" "$f" || exit 1; done < BUILD-ORDER-EUCLIDEAN-HODGE-UPPER.txt; lean AuditIwaniecActualR8910.lean'
```

## Actual planar and all-dimensional fixed-degree sharp lower witness

This supplement contains 23 additional kernel-checked Lean proof sources and an exact audit of 92 named statements. It formalizes the original §5 planar cutoff witness, the genuine radial derivatives including the origin, the central logarithmic integrals, and the exact cutoff-collar power integrals. Their ratio tends to p−1. Actual coordinate exterior primitives, signed insertion/deletion, isometric embedding, and product Lebesgue integration give the real planar compact C¹ witness.

For every dimension 2+m and homogeneous degree r+1 with 0≤r≤m, the normalized true transverse product field is P(x,y/L)+L⁻¹Q(x,y/L). Its genuine fixed-support power-integral limit and exact Lebesgue factor L^m yield the positive transverse cutoff mass times the planar energy. All transverse derivative components stay in the same required degree. The final `actual_all_degree_exterior_lower_witness` gives actual real compact C¹ primitives with nonzero plus norm and a minus/plus norm ratio exceeding any C<p−1, for p>2. This uses the original lower-bound construction and does not claim a separate mathematical novelty.

The actual operator's Fourier multiplier action on these primitive pairs, the full physical fundamental-solution realization, complex norm, operator extension, duality for p<2, and p=2 and extreme-degree endpoints remain separate. In particular these are sharp lower witnesses for the compact primitive class, not yet a fully formalized Euclidean operator norm theorem.

[Native audit](native-audit-all-degree-sharp-lower.json) · [Build order](BUILD-ORDER-ALL-DEGREE-SHARP-LOWER.txt)

After replaying preceding packages, run:

```sh
lake env sh -c 'set -e; export LEAN_PATH="$PWD:$LEAN_PATH"; while IFS= read -r f; do lean -j 1 -o "${f%.lean}.olean" "$f" || exit 1; done < BUILD-ORDER-ALL-DEGREE-SHARP-LOWER.txt; lean AuditIwaniecActualR1112.lean'
```


## Actual Fourier symbol and all-degree sharp lower witness

Ten additional proof sources and 45 distinct named checks pass the native Lean kernel (Lean 4.24.0, pinned Mathlib). The actual signed coordinate wedge and contraction give the weighted CAR and the original frequency symbol, selfadjoint and involutive away from zero. Its zero- and top-degree actions are the claimed negative and positive identities there. The derivative of the original compact primitives is transformed by actual coordinate Lebesgue/Fubini integration by parts, with cosine and sine parts, and actual complex Fourier coefficients agree with the literal exponential Bochner integral. The coordinate transform is identified with Mathlib's Euclidean Fourier integral; Fourier inversion gives uniqueness on the continuous integrable class.

For each dimension m+2, nontrivial homogeneous degree r+1 (r≤m), p>2, and C<p−1, the previous real compact primitive construction now produces actual continuous integrable complex Hilbert fields f and g (real coefficients embedded isometrically) of the same degree with the true Fourier multiplier relation at every frequency, including zero, and strict p-power norm ratio >C. This is an actual multiplier witness, not just a formal derivative ratio. The general L² operator construction, extension to all Lp, arbitrary-complex upper, potential/decay realization and duality remain separate. The complex symbol here is its verified real/imaginary extension.

[Native audit](native-audit-actual-fourier-symbol-lower.json) · [Build order](BUILD-ORDER-ACTUAL-FOURIER-SYMBOL-LOWER.txt)

After replaying preceding packages, run:

```sh
lake env sh -c 'set -e; export LEAN_PATH="$PWD:$LEAN_PATH"; while IFS= read -r f; do lean -j 1 -o "${f%.lean}.olean" "$f" || exit 1; done < BUILD-ORDER-ACTUAL-FOURIER-SYMBOL-LOWER.txt; lean AuditIwaniecActualR13.lean'
```


## Actual complex Hilbert Hodge Lp operator sharp constant (relative to stated analytic realization)

Eleven additional proof sources and 33 distinct named checks pass the native Lean kernel (Lean 4.24.0 and pinned Mathlib). The original periodic-to-Euclidean estimate now treats a finite-dimensional real Hilbert CAR family and the actual realification of complex exterior forms. Complex wedge and contraction have their literal coordinate signs and complex adjoints, with the real Hilbert adjoint agreeing with the complex one. The proof uses the joint Hilbert norm; it does not sum estimates on real and imaginary parts or on individual degrees. Actual cutoff dominated limits give the noncompact potential estimate under the original far-field decay; the actual mixed-Hessian CAR gives the negative Laplacian and sign-correct Hodge upper.

The true Mathlib Lp norm equals the integrated real power root. The compact all-degree lower witnesses are genuine Lp and L2 fields, with actual literal complex Fourier-symbol compatibility and strict sharp ratio in the true quotient norm. The dense-submodule extension is constructed as a continuous linear map and its sharp norm proved, not an assumed bounded extension. `actual_complex_Hodge_Lp_sharp_from_analytic_realization` gives the full direct-sum complex p>2 strong norm p−1, with actual sharp witnesses in every nontrivial degree, **relative to** the explicit dense linear multiplier domain, genuine C2 Poisson potential and standard far-field bounds for each domain element, and Fourier agreement on the compact Lp/L2 witness fields. These interfaces stipulate neither the target norm nor a p−1 estimate. The literal symbol itself preserves every degree, and away from zero frequency gives −I and I on the endpoint degrees.

The ordinary Fourier/Poisson analytic realization of those interfaces, including compatibility of the continuous compact witnesses with the dense domain, remains external. Closed homogeneous degree and real restrictions, p=2, duality for 1<p<2, and cross-exponent extension consistency remain separate; this is not a claim of an unconditional full original-manuscript formalization.

[Native audit](native-audit-actual-complex-hodge-lp-sharp.json) · [Build order](BUILD-ORDER-ACTUAL-COMPLEX-HODGE-LP-SHARP.txt)

After replaying preceding packages, run:

```sh
lake env sh -c 'set -e; export LEAN_PATH="$PWD:$LEAN_PATH"; while IFS= read -r f; do lean -j 1 -o "${f%.lean}.olean" "$f" || exit 1; done < BUILD-ORDER-ACTUAL-COMPLEX-HODGE-LP-SHARP.txt; lean AuditIwaniecActualR14.lean'
```
