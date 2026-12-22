import EHZAttainedMintySelection
import EHZOriginalGaugeOfLinearMinty
import Mathlib.Data.Real.Sqrt

/-!
From the literal symplectic unit polar and the unit contact-plane identity
to the positive symmetric symplectic quadratic gauge. The real geometry
and the complex analytic Minty step use one and the same restricted Hilbert
structure. No choice of subgradient, Minty law, or derivative of the gauge
is a hypothesis. The planar saturation, positive square root and capacity
comparison are not asserted here.
-/

noncomputable section
open Set
open scoped InnerProductSpace RealInnerProductSpace

namespace EHZQuarterTurn

section UnitPolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The literal unit-polar identity, with the order of the two arguments
in the original symplectic polar: every unit `v` tests `ω(v,w)`. -/
def SymplecticUnitPolar (g : E → ℝ) (J : E →ₗ[ℝ] E) : Prop :=
  ∀ w, g w ≤ 1 ↔ ∀ v, g v ≤ 1 → ⟪J v, w⟫_ℝ ≤ 1

private theorem gauge_zero_of_hom (g : E → ℝ)
    (hHom : ∀ (r : ℝ) v, g (r • v) = |r| * g v) : g 0 = 0 := by
  simpa only [zero_smul, abs_zero, zero_mul] using hHom 0 (0 : E)

/-- Scaling the actual unit polar gives all levels of duality, including
the zero threshold; no support maximizer is needed or chosen. -/
theorem selfPolarGaugeWitness_of_unitPolar (g : E → ℝ) (J : E →ₗ[ℝ] E)
    (hNonneg : ∀ v, 0 ≤ g v) (hDef : ∀ v, g v = 0 → v = 0)
    (hHom : ∀ (r : ℝ) v, g (r • v) = |r| * g v)
    (hSkew : ∀ x y, ⟪J x, y⟫_ℝ = -⟪x, J y⟫_ℝ)
    (hJ2 : ∀ x, J (J x) = -x)
    (hPolar : SymplecticUnitPolar g J) : SelfPolarGaugeWitness g J := by
  have hUnit (p : E) : g (J p) ≤ 1 ↔ ∀ v, g v ≤ 1 → ⟪p, v⟫_ℝ ≤ 1 := by
    have hj (v : E) : ⟪J v, J p⟫_ℝ = ⟪p, v⟫_ℝ := by
      calc
        _ = -⟪v, J (J p)⟫_ℝ := hSkew v (J p)
        _ = ⟪v, p⟫_ℝ := by rw [hJ2, inner_neg_right, neg_neg]
        _ = _ := real_inner_comm p v
    have hh : g (J p) ≤ 1 ↔ ∀ v, g v ≤ 1 → ⟪J v, J p⟫_ℝ ≤ 1 := hPolar (J p)
    simpa only [hj] using hh
  have hAll (p : E) : g (J p) ≤ 1 ↔ ∀ v, ⟪p, v⟫_ℝ ≤ g v := by
    constructor
    · intro hp v
      by_cases hz : g v = 0
      · rw [hDef v hz, inner_zero_right]
        exact hNonneg 0
      · have hv : 0 < g v := lt_of_le_of_ne (hNonneg v) (fun he : 0 = g v => hz (Eq.symm he))
        have hg : g ((g v)⁻¹ • v) = 1 := by
          rw [hHom, abs_of_nonneg (inv_nonneg.mpr hv.le), inv_mul_cancel₀ hz]
        have h := (hUnit p).1 hp ((g v)⁻¹ • v) hg.le
        rw [real_inner_smul_right] at h
        have hh := mul_le_mul_of_nonneg_left h hv.le
        rw [← mul_assoc, mul_inv_cancel₀ hz, one_mul, mul_one] at hh
        exact hh
    · intro hp
      exact (hUnit p).2 fun v hv => (hp v).trans hv
  intro p t ht
  by_cases hz : t = 0
  · subst t
    constructor
    · intro hp
      have hj : J p = 0 := hDef _ (le_antisymm hp (hNonneg _))
      have hn : -p = 0 := by rw [← hJ2 p, hj, map_zero]
      have he : p = 0 := neg_eq_zero.mp hn
      simp [he]
    · intro hp
      have hh : ⟪p, p⟫_ℝ ≤ 0 := by simpa only [zero_mul] using hp p
      have he : p = 0 := real_inner_self_nonpos.mp hh
      simp [he, gauge_zero_of_hom g hHom]
  · have hp : 0 < t := lt_of_le_of_ne ht (fun he : 0 = t => hz (Eq.symm he))
    let q : E := t⁻¹ • p
    have hq : t • q = p := by
      dsimp only [q]
      rw [smul_smul, mul_inv_cancel₀ hz, one_smul]
    have hJq : t • J q = J p := by rw [← J.map_smul, hq]
    have hg : g (J p) = t * g (J q) := by
      calc
        _ = g (t • J q) := congrArg g hJq.symm
        _ = _ := by rw [hHom, abs_of_nonneg ht]
    have hi (v : E) : ⟪p, v⟫_ℝ = t * ⟪q, v⟫_ℝ := by
      calc
        _ = ⟪t • q, v⟫_ℝ := congrArg (fun w : E => ⟪w, v⟫_ℝ) hq.symm
        _ = _ := real_inner_smul_left q v t
    constructor
    · intro h v
      have hSmall : t * g (J q) ≤ t * 1 := by
        calc
          _ = g (J p) := hg.symm
          _ ≤ t := h
          _ = _ := (mul_one t).symm
      have h' := (hAll q).1 ((mul_le_mul_iff_of_pos_left hp).1 hSmall) v
      rw [hi v]
      exact mul_le_mul_of_nonneg_left h' ht
    · intro h
      have h' (v : E) : ⟪q, v⟫_ℝ ≤ g v := by
        have hv := h v
        rw [hi v] at hv
        exact (mul_le_mul_iff_of_pos_left hp).1 hv
      calc
        _ = t * g (J q) := hg
        _ ≤ t * 1 := mul_le_mul_of_nonneg_left ((hAll q).2 h') ht
        _ = t := mul_one t

/-- The squared genuine gauge is convex, from the triangle inequality,
nonnegativity and real homogeneity; convexity is not taken separately. -/
theorem convexOn_gaugeEnergy_of_gauge (g : E → ℝ)
    (hNonneg : ∀ v, 0 ≤ g v) (hSubadd : ∀ u v, g (u + v) ≤ g u + g v)
    (hHom : ∀ (r : ℝ) v, g (r • v) = |r| * g v) :
    ConvexOn ℝ (Set.univ : Set E) (gaugeEnergy g) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have hle : g (a • x + b • y) ≤ a * g x + b * g y := by
    have h := hSubadd (a • x) (b • y)
    rw [hHom, hHom, abs_of_nonneg ha, abs_of_nonneg hb] at h
    exact h
  have hs : g (a • x + b • y) ^ 2 ≤ (a * g x + b * g y) ^ 2 :=
    pow_le_pow_left₀ (hNonneg _) hle 2
  have he : a * g x ^ 2 + b * g y ^ 2 - (a * g x + b * g y) ^ 2 =
      (a * b) * (g x - g y) ^ 2 := by
    have hb' : b = 1 - a := by linarith only [hab]
    rw [hb']
    ring
  have hp : 0 ≤ (a * b) * (g x - g y) ^ 2 :=
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  simp only [gaugeEnergy, smul_eq_mul]
  linarith only [hs, he, hp]

end UnitPolar

section CompatibleHilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

local instance restrictedRealHilbert : InnerProductSpace ℝ E :=
  InnerProductSpace.rclikeToReal ℂ E

local instance restrictedRealScalarTower : IsScalarTower ℝ ℂ E where
  smul_assoc r z x := by
    rw [Complex.real_smul]
    change ((r : ℂ) * z) • x = (r : ℂ) • (z • x)
    exact mul_smul _ _ _

/-- The complex structure of this very same real restriction. -/
def mintyComplexStructure : E →ₗ[ℝ] E where
  toFun x := Complex.I • x
  map_add' x y := smul_add _ _ _
  map_smul' r x := by
    change Complex.I • ((r : ℂ) • x) = (r : ℂ) • (Complex.I • x)
    rw [smul_smul, smul_smul, mul_comm]

private theorem restrictedInner_apply (x y : E) : ⟪x, y⟫_ℝ = (⟪x, y⟫_ℂ).re := rfl

private theorem restrictedInnerSL_eq (p : E) : innerSL ℝ p = realFunctional p := by
  apply ContinuousLinearMap.ext
  intro v
  calc
    _ = ⟪p, v⟫_ℝ := innerSL_apply ℝ p v
    _ = _ := rfl

private theorem mintyJ_sq (v : E) :
    mintyComplexStructure (mintyComplexStructure v) = -v := by
  change Complex.I • (Complex.I • v) = -v
  rw [smul_smul, Complex.I_mul_I, neg_one_smul]

private theorem mintyJ_skew (x y : E) :
    ⟪mintyComplexStructure x, y⟫_ℝ = -⟪x, mintyComplexStructure y⟫_ℝ := by
  change (⟪Complex.I • x, y⟫_ℂ).re = -(⟪x, Complex.I • y⟫_ℂ).re
  have hL : ⟪Complex.I • x, y⟫_ℂ = star Complex.I * ⟪x, y⟫_ℂ := by
    simpa only [starRingEnd_apply] using (inner_smul_left (𝕜 := ℂ) x y Complex.I)
  have hR : ⟪x, Complex.I • y⟫_ℂ = Complex.I * ⟪x, y⟫_ℂ :=
    inner_smul_right (𝕜 := ℂ) x y Complex.I
  have hI : star Complex.I = -Complex.I := by
    simpa only [Complex.star_def] using Complex.conj_I
  calc
    _ = (star Complex.I * ⟪x, y⟫_ℂ).re := congrArg Complex.re hL
    _ = (-(Complex.I * ⟪x, y⟫_ℂ)).re := by rw [hI, neg_mul]
    _ = -(Complex.I * ⟪x, y⟫_ℂ).re := Complex.neg_re _
    _ = _ := congrArg (fun z : ℝ => -z) (congrArg Complex.re hR.symm)

/-- The exact supporting graph meets every Minty fibre and its attained
selection is linear. It is not assumed single-valued before attainment
and strict-convexity uniqueness are proved. -/
theorem linear_minty_of_selfPolar_contactPlanes [FiniteDimensional ℝ E]
    (g : E → ℝ) (hCont : Continuous g)
    (hNonneg : ∀ v, 0 ≤ g v) (hDef : ∀ v, g v = 0 → v = 0)
    (hHom : ∀ (r : ℝ) v, g (r • v) = |r| * g v)
    (hSubadd : ∀ u v, g (u + v) ≤ g u + g v)
    (hPolar : SymplecticUnitPolar g mintyComplexStructure)
    (hPlane : UnitContactPlaneWitness g mintyComplexStructure) :
    ∃ A : E →ₗ[ℝ] E,
      (∀ x, Supports (gaugeEnergy g) (A x) (x - A x)) ∧
      (∀ x y, ⟪A x, y⟫_ℝ = ⟪A y, x⟫_ℝ) ∧
      (∀ x, A (mintyComplexStructure x) + mintyComplexStructure (A x) =
        mintyComplexStructure x) := by
  let H : E → ℝ := gaugeEnergy g
  let J : E →ₗ[ℝ] E := mintyComplexStructure
  have hc : Continuous H := by
    change Continuous (fun x : E => g x ^ (2 : ℕ) / (2 : ℝ))
    exact (hCont.pow 2).div_const 2
  have hn (v : E) : 0 ≤ H v := by
    change 0 ≤ g v ^ 2 / 2
    positivity
  have hz : H 0 = 0 := by simp [H, gaugeEnergy, gauge_zero_of_hom g hHom]
  have hh (r : ℝ) (v : E) : H (r • v) = r ^ 2 * H v := by
    change g (r • v) ^ 2 / 2 = r ^ 2 * (g v ^ 2 / 2)
    rw [hHom, mul_pow, sq_abs]
    ring
  have hC : ConvexOn ℝ (Set.univ : Set E) H := convexOn_gaugeEnergy_of_gauge g hNonneg hSubadd hHom
  obtain ⟨P, hGraph, hUnique⟩ := exists_unique_minty_selection H hc hC hn hz
  let a : ℝ := Real.sqrt (1 / 2)
  have hass : a ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have ha : 2 * a ^ 2 = 1 := by linarith only [hass]
  have hd : SelfPolarGaugeWitness g J :=
    selfPolarGaugeWitness_of_unitPolar g J hNonneg hDef hHom mintyJ_skew mintyJ_sq hPolar
  have hRotation (u p : E) (h : Supports H u p) :
      Supports H (a • u + a • (Complex.I • p)) (a • p + a • (Complex.I • u)) :=
    supports_rotates_of_unit_contact_plane g J hNonneg hDef hHom hd mintyJ_skew mintyJ_sq
      hPlane a ha u p h
  have hTurn := quarter_turn_law_of_rotated_minty_graph (Supports H) P a hGraph hUnique hRotation
  let Φ : E → ℝ := fun x => mintyObjective H x (P x)
  have hG (x : E) : HasFDerivAt Φ (realFunctional (P x)) x := by
    rw [← restrictedInnerSL_eq]
    exact minty_conjugate_hasFDerivAt H P hGraph x
  have hPhi : ∀ (r : ℝ) x, Φ (r • x) = r ^ 2 * Φ x :=
    minty_conjugate_homogeneous H P hGraph hn hh
  obtain ⟨A, hA, hSym, hAnti, _⟩ := minty_quarter_turn_rigidity Φ P a ha hG hPhi hTurn
  refine ⟨A, ?_, ?_, hAnti⟩
  · intro x
    simpa only [hA x] using hGraph x
  · intro x y
    simpa only [restrictedInner_apply] using hSym x y

/-- The manuscript's positive symmetric symplectic inverse shift, recovered
as the original gauge, starting from the literal self-polar and contact
sections. This is the algebraic endpoint before taking its positive square
root; no capacity normalization or planar comparison is inferred. -/
theorem quadratic_symplectic_gauge_of_selfPolar_contactPlanes [FiniteDimensional ℝ E]
    (g : E → ℝ) (hCont : Continuous g)
    (hNonneg : ∀ v, 0 ≤ g v) (hDef : ∀ v, g v = 0 → v = 0)
    (hHom : ∀ (r : ℝ) v, g (r • v) = |r| * g v)
    (hSubadd : ∀ u v, g (u + v) ≤ g u + g v)
    (hPolar : SymplecticUnitPolar g mintyComplexStructure)
    (hPlane : UnitContactPlaneWitness g mintyComplexStructure) :
    ∃ S : E →ₗ[ℝ] E,
      (∀ u, g u ^ 2 = ⟪S u, u⟫_ℝ) ∧
      (∀ u, u ≠ 0 → 0 < ⟪S u, u⟫_ℝ) ∧
      (∀ u v, ⟪S u, v⟫_ℝ = ⟪S v, u⟫_ℝ) ∧
      (∀ u, S (mintyComplexStructure (S u)) = mintyComplexStructure u) := by
  let J : E →ₗ[ℝ] E := mintyComplexStructure
  obtain ⟨A, hGraph, hSym, hAnti⟩ :=
    linear_minty_of_selfPolar_contactPlanes g hCont hNonneg hDef hHom hSubadd hPolar hPlane
  have hDual : SelfPolarGaugeWitness g J :=
    selfPolarGaugeWitness_of_unitPolar g J hNonneg hDef hHom mintyJ_skew mintyJ_sq hPolar
  obtain ⟨e, he, hGauge, hPos, hSSym⟩ :=
    gauge_eq_inverse_linear_minty_quadratic g J A hNonneg hDef hHom hDual hSym hGraph
  let S : E →ₗ[ℝ] E := e.symm.toLinearMap - LinearMap.id
  have hs (u : E) : S u = e.symm u - u := rfl
  have hEA (u : E) : e.symm (A u) = u :=
    (congrArg e.symm (he u).symm).trans (e.symm_apply_apply u)
  have hAE (u : E) : A (e.symm u) = u :=
    (he (e.symm u)).symm.trans (e.apply_symm_apply u)
  refine ⟨S, hGauge, hPos, hSSym, ?_⟩
  intro u
  have haux : A (J (e.symm u)) = J (e.symm u - u) := by
    rw [map_sub]
    apply eq_sub_of_add_eq
    simpa only [hAE] using hAnti (e.symm u)
  have hins : e.symm (J (e.symm u - u)) = J (e.symm u) := by
    rw [← haux, hEA]
  change S (J (S u)) = J u
  rw [hs (J (S u)), hs u, hins, map_sub]
  abel

end CompatibleHilbert
end EHZQuarterTurn

#print axioms EHZQuarterTurn.selfPolarGaugeWitness_of_unitPolar
#print axioms EHZQuarterTurn.convexOn_gaugeEnergy_of_gauge
#print axioms EHZQuarterTurn.linear_minty_of_selfPolar_contactPlanes
#print axioms EHZQuarterTurn.quadratic_symplectic_gauge_of_selfPolar_contactPlanes
