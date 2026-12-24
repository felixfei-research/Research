import EHZActualNormalizedBodyCompleteRigidity

noncomputable section
open Set
open LinearMap (BilinForm)
open scoped Pointwise InnerProductSpace RealInnerProductSpace
namespace EHZQuarterTurn

section ScalingPolarity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual set polar scales contravariantly, not merely its gauge. -/
theorem actualPolar_positive_dilation (B : BilinForm ℝ E) (X : Set E) (r : ℝ) (hr : 0<r) :
    gaugeSymplecticPolar B (r • X)=r⁻¹ • gaugeSymplecticPolar B X := by
  ext z
  rw [mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hr.ne'),inv_inv]
  change (∀ x∈r • X,B x z≤1) ↔ (∀ x∈X,B x (r • z)≤1)
  constructor
  · intro h x hx
    have hh := h (r • x) ⟨x,hx,rfl⟩
    simpa only [LinearMap.BilinForm.smul_left,LinearMap.BilinForm.smul_right] using hh
  · intro h x hx
    obtain ⟨u,hu,rfl⟩ := hx
    simpa only [LinearMap.BilinForm.smul_left,LinearMap.BilinForm.smul_right] using h u hu

/-- Symplectic polarity commutes with the actual image of a set under a
linear symplectic equivalence. -/
theorem actualPolar_symplectic_image (B : BilinForm ℝ E) (X : Set E)
    (U : E ≃ₗ[ℝ] E) (hU : ∀ x y, B (U x) (U y)=B x y) :
    gaugeSymplecticPolar B (U '' X)=U '' gaugeSymplecticPolar B X := by
  ext z
  obtain ⟨v,rfl⟩ := U.surjective z
  constructor
  · intro h
    refine ⟨v,?_,rfl⟩
    intro x hx
    have hh := h (U x) ⟨x,hx,rfl⟩
    simpa only [hU] using hh
  · rintro ⟨v',hv',he⟩
    have hv : v'=v := U.injective he
    subst v'
    rintro z ⟨x,hx,rfl⟩
    rw [hU]
    exact hv' x hx

end ScalingPolarity

section HilbertBall
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

local instance restrictedRealBodyHilbertForCapacity : InnerProductSpace ℝ E :=
  InnerProductSpace.rclikeToReal ℂ E

theorem actualHilbertJ_norm (x : E) : ‖mintyComplexStructure x‖=‖x‖ := by
  change ‖Complex.I • x‖=‖x‖
  rw [norm_smul,Complex.norm_I,one_mul]

private theorem actualHilbertJ_square (x : E) : mintyComplexStructure (mintyComplexStructure x)=-x := by
  change Complex.I • (Complex.I • x)=-x
  rw [smul_smul,Complex.I_mul_I,neg_one_smul]

/-- Actual Euclidean unit closed ball is its literal symplectic polar. -/
theorem actualHilbertUnitBall_self_polar :
    gaugeSymplecticPolar actualHilbertSymplecticForm (Metric.closedBall (0:E) 1)=
      Metric.closedBall (0:E) 1 := by
  ext z
  change (∀ x∈Metric.closedBall (0:E) 1, actualHilbertSymplecticForm x z≤1) ↔
    z∈Metric.closedBall (0:E) 1
  rw [Metric.mem_closedBall,dist_zero_right]
  constructor
  · intro h
    by_contra! hz
    have hn : 0<‖z‖ := zero_lt_one.trans hz
    let x : E := -(‖z‖⁻¹ • mintyComplexStructure z)
    have hxn : ‖x‖≤1 := by
      change ‖-(‖z‖⁻¹ • mintyComplexStructure z)‖≤1
      rw [norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),actualHilbertJ_norm,inv_mul_cancel₀ hn.ne']
    have hx : x∈Metric.closedBall (0:E) 1 := by
      rw [Metric.mem_closedBall,dist_zero_right]
      exact hxn
    have hj : mintyComplexStructure x=‖z‖⁻¹ • z := by
      change mintyComplexStructure (-(‖z‖⁻¹ • mintyComplexStructure z))=_
      rw [map_neg,map_smul,actualHilbertJ_square,smul_neg,neg_neg]
    have hh := h x hx
    rw [actualHilbertSymplecticForm_apply,hj,real_inner_smul_left,real_inner_self_eq_norm_sq] at hh
    rw [pow_two,← mul_assoc,inv_mul_cancel₀ hn.ne',one_mul] at hh
    exact (not_le_of_gt hz) hh
  · intro hz x hx
    rw [Metric.mem_closedBall,dist_zero_right] at hx
    rw [actualHilbertSymplecticForm_apply]
    calc
      _ ≤ ‖mintyComplexStructure x‖*‖z‖ := real_inner_le_norm _ _
      _ = ‖x‖*‖z‖ := by rw [actualHilbertJ_norm]
      _ ≤ 1*1 := mul_le_mul hx hz (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

end HilbertBall
end EHZQuarterTurn

#print axioms EHZQuarterTurn.actualPolar_positive_dilation
#print axioms EHZQuarterTurn.actualPolar_symplectic_image
#print axioms EHZQuarterTurn.actualHilbertUnitBall_self_polar
