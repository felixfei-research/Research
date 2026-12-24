import EHZActualCapacityPolarityScaling

noncomputable section
open Set MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace Pointwise
namespace EHZQuarterTurn
section ActualPolarBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℝ E]

local instance restrictedRealBodyHilbertForPolar : InnerProductSpace ℝ E :=
  InnerProductSpace.rclikeToReal ℂ E

private theorem actualPolarJ_square (x : E) : mintyComplexStructure (mintyComplexStructure x)=-x := by
  change Complex.I • (Complex.I • x)=-x
  rw [smul_smul,Complex.I_mul_I,neg_one_smul]

/-- The literal symplectic polar of the original compact centered symmetric
convex body is again compact, convex, centrally symmetric, and has zero
in its interior. No capacity axioms or double-polar theorem. -/
theorem actualHilbertPolarBody_data
    (K : ConvexBody E) (h0 : (0:E)∈interior (K:Set E)) (hSym : ∀ z∈(K:Set E),-z∈(K:Set E)) :
    IsCompact (gaugeSymplecticPolar actualHilbertSymplecticForm (K:Set E)) ∧
      Convex ℝ (gaugeSymplecticPolar actualHilbertSymplecticForm (K:Set E)) ∧
      (∀ z∈gaugeSymplecticPolar actualHilbertSymplecticForm (K:Set E),
        -z∈gaugeSymplecticPolar actualHilbertSymplecticForm (K:Set E)) ∧
      (0:E)∈interior (gaugeSymplecticPolar actualHilbertSymplecticForm (K:Set E)) := by
  let B : LinearMap.BilinForm ℝ E := actualHilbertSymplecticForm
  let P := gaugeSymplecticPolar B (K:Set E)
  have hClosed : IsClosed P := by
    have hInter : P=⋂ x : K, {z:E | B (x:E) z≤1} := by
      ext z
      change (∀ x∈(K:Set E), B x z≤1) ↔ _
      simp only [mem_iInter,mem_setOf_eq]
      exact ⟨fun h x => h _ x.property,fun h x hx => h ⟨x,hx⟩⟩
    rw [hInter]
    exact isClosed_iInter fun x => isClosed_le (B (x:E)).continuous_of_finiteDimensional continuous_const
  obtain ⟨δ,hδ,hδK⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  have hBound : P⊆Metric.closedBall (0:E) (2/δ) := by
    intro z hz
    rw [Metric.mem_closedBall,dist_zero_right]
    by_cases hZ : z=0
    · rw [hZ,norm_zero]; positivity
    have hn : 0<‖z‖ := norm_pos_iff.mpr hZ
    let r := δ/(2*‖z‖)
    have hr : 0<r := div_pos hδ (by positivity)
    let x : E := -(r • mintyComplexStructure z)
    have hxn : ‖x‖=δ/2 := by
      change ‖-(r • mintyComplexStructure z)‖=_
      rw [norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos hr,actualHilbertJ_norm]
      dsimp [r]
      field_simp [hn.ne']
    have hx : x∈(K:Set E) := by
      apply hδK
      rw [Metric.mem_ball,dist_zero_right,hxn]
      linarith only [hδ]
    have hj : mintyComplexStructure x=r • z := by
      change mintyComplexStructure (-(r • mintyComplexStructure z))=_
      rw [map_neg,map_smul,actualPolarJ_square,smul_neg,neg_neg]
    have hh := hz x hx
    change actualHilbertSymplecticForm x z≤1 at hh
    rw [actualHilbertSymplecticForm_apply,hj,real_inner_smul_left,real_inner_self_eq_norm_sq] at hh
    have he : r*‖z‖^2=δ*‖z‖/2 := by dsimp [r]; field_simp [hn.ne']
    rw [he] at hh
    apply (le_div_iff₀ hδ).mpr
    nlinarith [hh]
  refine ⟨(isCompact_closedBall _ _).of_isClosed_subset hClosed hBound,?_,?_,?_⟩
  · intro u hu v hv a b ha hb hab
    intro x hx
    rw [LinearMap.BilinForm.add_right,LinearMap.BilinForm.smul_right,LinearMap.BilinForm.smul_right]
    have hu' := hu x hx
    have hv' := hv x hx
    calc
      _ ≤ a*1+b*1 := add_le_add (mul_le_mul_of_nonneg_left hu' ha) (mul_le_mul_of_nonneg_left hv' hb)
      _ = 1 := by simpa only [mul_one] using hab
  · intro z hz x hx
    have h := hz (-x) (hSym x hx)
    rwa [LinearMap.BilinForm.neg_left,← LinearMap.BilinForm.neg_right] at h
  · obtain ⟨R,hR⟩ := K.isCompact.isBounded.subset_closedBall (0:E)
    let M := max R 1
    have hM : 0<M := zero_lt_one.trans_le (le_max_right _ _)
    let ε := (2*M)⁻¹
    have hε : 0<ε := inv_pos.mpr (by positivity)
    apply mem_interior_iff_mem_nhds.mpr
    apply Filter.mem_of_superset (Metric.ball_mem_nhds _ hε)
    intro z hz x hx
    have hxn : ‖x‖≤M := by
      have h := hR hx
      rw [Metric.mem_closedBall,dist_zero_right] at h
      exact h.trans (le_max_left _ _)
    have hzn : ‖z‖≤ε := by
      rw [Metric.mem_ball,dist_zero_right] at hz
      exact hz.le
    change ⟪mintyComplexStructure x,z⟫_ℝ≤1
    calc
      _ ≤ ‖mintyComplexStructure x‖*‖z‖ := real_inner_le_norm _ _
      _ = ‖x‖*‖z‖ := by rw [actualHilbertJ_norm]
      _ ≤ M*ε := mul_le_mul hxn hzn (norm_nonneg _) hM.le
      _ = 1/2 := by dsimp [ε]; field_simp [hM.ne']
      _ ≤ 1 := by norm_num

/-- Actual polar packaged as a convex body for applying the original
central-symmetry reduction theorem on each side. -/
def actualHilbertPolarConvexBody
    (K : ConvexBody E) (h0 : (0:E)∈interior (K:Set E)) (hSym : ∀ z∈(K:Set E),-z∈(K:Set E)) :
    ConvexBody E where
  carrier := gaugeSymplecticPolar actualHilbertSymplecticForm (K:Set E)
  convex' := (actualHilbertPolarBody_data K h0 hSym).2.1
  isCompact' := (actualHilbertPolarBody_data K h0 hSym).1
  nonempty' := ⟨0,interior_subset (actualHilbertPolarBody_data K h0 hSym).2.2.2⟩

theorem actualHilbertPolarConvexBody_coe
    (K : ConvexBody E) (h0 : (0:E)∈interior (K:Set E)) (hSym : ∀ z∈(K:Set E),-z∈(K:Set E)) :
    (actualHilbertPolarConvexBody K h0 hSym : Set E)=gaugeSymplecticPolar actualHilbertSymplecticForm (K:Set E) := rfl

end ActualPolarBody
end EHZQuarterTurn

#print axioms EHZQuarterTurn.actualHilbertPolarBody_data
