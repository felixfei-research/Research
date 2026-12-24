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
