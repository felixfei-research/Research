import GWNoACChamberEstimate
import GWNoACHyperbolicArea

open scoped ENNReal InnerProductSpace
open Set MeasureTheory
noncomputable section
namespace GWNoAC

abbrev HyperbolicL2 := Lp ℝ 2 hyperbolicArea

def pullL2 (T : Upper ≃ᵐ Upper) (hT : MeasurePreserving T hyperbolicArea hyperbolicArea) :
    HyperbolicL2 ≃ₗᵢ[ℝ] HyperbolicL2 where
  __ := Lp.compMeasurePreservingₗᵢ ℝ T hT
  invFun := Lp.compMeasurePreserving T.symm (MeasurePreserving.symm T hT)
  left_inv f := by
    apply Lp.ext
    have hE := Lp.coeFn_compMeasurePreserving f hT
    filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving T hT f)
        (MeasurePreserving.symm T hT),(MeasurePreserving.symm T hT).quasiMeasurePreserving.ae hE] with x hx hx'
    exact hx.trans (by simpa only [Function.comp_apply,T.apply_symm_apply] using hx')
  right_inv f := by
    apply Lp.ext
    have hE := Lp.coeFn_compMeasurePreserving f (MeasurePreserving.symm T hT)
    filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving T.symm (MeasurePreserving.symm T hT) f)
        hT,hT.quasiMeasurePreserving.ae hE] with x hx hx'
    exact hx.trans (by simpa only [Function.comp_apply,T.symm_apply_apply] using hx')

theorem pullL2_apply (T : Upper ≃ᵐ Upper) (hT : MeasurePreserving T hyperbolicArea hyperbolicArea) (f : HyperbolicL2) :
    pullL2 T hT f =ᵐ[hyperbolicArea] f ∘ T :=
  Lp.coeFn_compMeasurePreserving f hT

theorem hyp_norm_sq (f : HyperbolicL2) : ‖f‖^2 = ∫ x, f x^2 ∂hyperbolicArea := by
  rw [←real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  simp [real_inner_comm,pow_two]

theorem hyp_pull_correlation (T : Upper ≃ᵐ Upper) (hT : MeasurePreserving T hyperbolicArea hyperbolicArea)
    (f : HyperbolicL2) : 2*⟪f,pullL2 T hT f⟫_ℝ = ∫ x, 2*f x*f (T x) ∂hyperbolicArea := by
  rw [MeasureTheory.L2.inner_def,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [pullL2_apply T hT f] with x hx
  change (pullL2 T hT f : Upper→ℝ) x = f (T x) at hx
  rw [hx]
  simp [mul_assoc,mul_comm,mul_left_comm]

theorem hyp_positive_shear_gap (p q : ℝ) (hp : 15/4≤p) (hq : 15/4≤q)
    (f : HyperbolicL2) :
    (4-2*Real.sqrt 3)*‖f‖^2 ≤
      ‖f-pullL2 (shiftU p) (shift_area p) f‖^2 + ‖f-pullL2 (lowerU q) (lower_area q) f‖^2 := by
  have h := chamber_exact_adjacency hyperbolicArea f (Lp.memLp f)
     (shiftU p) (lowerU q) (shift_area p) (lower_area q)
     (chamberMinus p) (chamberPlus p) (invU ⁻¹' chamberMinus q) (invU ⁻¹' chamberPlus q)
     (chamberMinus_measurable p) (chamberPlus_measurable p)
     (invU.measurable (chamberMinus_measurable q)) (invU.measurable (chamberPlus_measurable q))
     (chamber_separation p q hp hq) (upper_exact_chamber p) (lower_exact_chamber q)
  rw [←hyp_pull_correlation (shiftU p) (shift_area p) f,←hyp_pull_correlation (lowerU q) (lower_area q) f,←hyp_norm_sq] at h
  simp only [norm_sub_sq_real,(pullL2 (shiftU p) (shift_area p)).norm_map,
    (pullL2 (lowerU q) (lower_area q)).norm_map]
  linarith

theorem pullL2_symm (T : Upper ≃ᵐ Upper) (hT : MeasurePreserving T hyperbolicArea hyperbolicArea)
    (f : HyperbolicL2) : pullL2 T.symm (MeasurePreserving.symm T hT) f = (pullL2 T hT).symm f :=
  rfl

theorem pullL2_symm_defect (T : Upper ≃ᵐ Upper) (hT : MeasurePreserving T hyperbolicArea hyperbolicArea)
    (f : HyperbolicL2) : ‖f-pullL2 T.symm (MeasurePreserving.symm T hT) f‖ = ‖f-pullL2 T hT f‖ := by
  let P := pullL2 T hT
  rw [pullL2_symm T hT f, ← P.norm_map (f-P.symm f),map_sub,P.apply_symm_apply,norm_sub_rev]

theorem shift_symm_neg (p : ℝ) : (shiftU p).symm = shiftU (-p) := by
  ext z
  rfl

theorem lower_symm_neg (p : ℝ) : (lowerU p).symm = lowerU (-p) := by
  ext z
  rfl

theorem hyp_signed_shear_gap (p q : ℝ) (hp : 15/4≤|p|) (hq : 15/4≤|q|)
    (f : HyperbolicL2) :
    (4-2*Real.sqrt 3)*‖f‖^2 ≤
      ‖f-pullL2 (shiftU p) (shift_area p) f‖^2 + ‖f-pullL2 (lowerU q) (lower_area q) f‖^2 := by
  have h := hyp_positive_shear_gap |p| |q| hp hq f
  have hs : ‖f-pullL2 (shiftU |p|) (shift_area |p|) f‖ = ‖f-pullL2 (shiftU p) (shift_area p) f‖ := by
    by_cases h : 0≤p
    · simp [abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h)]
      convert pullL2_symm_defect (shiftU p) (shift_area p) f using 2 <;>
        simp only [shift_symm_neg]
  have hl : ‖f-pullL2 (lowerU |q|) (lower_area |q|) f‖ = ‖f-pullL2 (lowerU q) (lower_area q) f‖ := by
    by_cases h : 0≤q
    · simp [abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h)]
      convert pullL2_symm_defect (lowerU q) (lower_area q) f using 2 <;>
        simp only [lower_symm_neg]
  rwa [hs,hl] at h

#print axioms hyp_signed_shear_gap
end GWNoAC
