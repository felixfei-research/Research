import NeutralFrohlichActualShortWeakAffinePath
import NeutralFrohlichActualShortWeakRadius

/-! Actual moving-center and moving-radius weak short-vector
differentiation: identify the two affine test derivatives separately.
The derivative in radius is the literal regular D profile, rather
than a supplied weak divergence correction. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators
namespace NeutralFrohlichGram

lemma actual_short_scaled_pair_integral (R:ℝ) (hR:0<R) (a:PhysSpace)
    (l:Fin 3) (G:PhysSpace→ℝ):
    (∫ y,scaledShortProfile R R⁻¹ (fixedRadialH l) a y*G y) =
      R^2*(∫ z,fixedRadialH l z*G (a+R•z)) := by
  let P:=fun z=>fixedRadialH l z*G (radialAffine R a z)
  have he(y:PhysSpace):scaledShortProfile R R⁻¹ (fixedRadialH l) a y*G y=
      R⁻¹*P (R⁻¹•(y-a)):=by
    unfold P scaledShortProfile
    rw [radial_affine_inverse R hR a y]
    ring
  simp_rw [he,integral_const_mul,translated_physical_scale_integral R hR]
  rw [←mul_assoc,show R⁻¹*R^3=R^2 by field_simp [hR.ne']]
  rfl

lemma actual_short_radius_affine_identity (R:ℝ) (hR:0<R) (a:PhysSpace)
    (l:Fin 3) (φ:PhysSpace→ℝ) (hφ:ContDiff ℝ 1 φ) (hc:HasCompactSupport φ):
    (∫ y,scaledShortProfile R ((R⁻¹)^2) (fixedRadialD l) a y*φ y)=
      2*R*(∫ z,fixedRadialH l z*φ (a+R•z))+
      R^2*(∫ z,fixedRadialH l z*fderiv ℝ φ (a+R•z) z) := by
  let r:ℝ→ℝ:=fun t=>R+t
  have hr(t:ℝ)(ht:t∈ball (0:ℝ) 1):HasDerivAt r 1 t:=by
    simpa [r] using (hasDerivAt_id t).const_add R
  have h1:=actual_short_affine_physical_pairing l φ hφ hc a 0 r (fun _=>1) 1 1
    zero_lt_one zero_le_one hr (fun t _=>by norm_num) (by simpa [r] using hR)
  have h2 := (actual_short_radius_weak_pairing R hR a l φ hφ hc).2
  have h3:HasDerivAt (fun t:ℝ=>∫ y,scaledShortProfile (r t) (r t)⁻¹ (fixedRadialH l) (a+t•(0:PhysSpace)) y*φ y)
      (∫ y,scaledShortProfile R ((R⁻¹)^2) (fixedRadialD l) a y*φ y) 0 := by
    have hr0:HasDerivAt r 1 (0:ℝ):=hr 0 (mem_ball_self zero_lt_one)
    have h2':HasDerivAt (fun t:ℝ=>∫ y,scaledShortProfile t t⁻¹ (fixedRadialH l) a y*φ y)
        (∫ y,scaledShortProfile R ((R⁻¹)^2) (fixedRadialD l) a y*φ y) (r 0) := by simpa [r] using h2
    simpa only [Function.comp_apply,mul_one,smul_zero,add_zero] using h2'.comp 0 hr0
  have hh:=h3.deriv.symm.trans h1.deriv
  simpa [r] using hh

lemma actual_short_affine_test_linear_integrable (R:ℝ) (a v:PhysSpace) (d:ℝ)
    (l:Fin 3) (φ:PhysSpace→ℝ) (hφ:ContDiff ℝ 1 φ) (hc:HasCompactSupport φ) :
    Integrable (fun z=>fixedRadialH l z*fderiv ℝ φ (a+R•z) v) volume ∧
    Integrable (fun z=>fixedRadialH l z*fderiv ℝ φ (a+R•z) (d•z)) volume := by
  obtain ⟨C,hC,_,hDb⟩:=actual_compact_test_global_bounds φ hφ hc
  have hf:=actual_fixed_H_integrable l
  have hg:Continuous (fun z=>fderiv ℝ φ (a+R•z)):=(contDiff_one_iff_fderiv.mp hφ).2.comp (by fun_prop)
  constructor
  · apply (hf.norm.const_mul (C*‖v‖)).mono'
      (hf.aestronglyMeasurable.mul (hg.clm_apply continuous_const).aestronglyMeasurable)
    apply Eventually.of_forall
    intro z
    rw [Pi.mul_apply,norm_mul,mul_comm (C*‖v‖)]
    exact mul_le_mul_of_nonneg_left (((fderiv ℝ φ (a+R•z)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hDb _) (norm_nonneg _))) (norm_nonneg _)
  · apply (hf.norm.const_mul (C*|d|)).mono'
      (hf.aestronglyMeasurable.mul (hg.clm_apply (by fun_prop)).aestronglyMeasurable)
    apply Eventually.of_forall
    intro z
    by_cases hz:1≤‖z‖
    · rw [Pi.mul_apply,show fixedRadialH l z=0 from unit_radial_H_exterior_zero _
        actual_unit_cutoff_properties.2.2.1 l z hz,zero_mul,norm_zero,mul_zero]
    have hn:‖d•z‖≤|d|:=by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (le_of_lt (lt_of_not_ge hz))
    rw [Pi.mul_apply,norm_mul,mul_comm (C*|d|)]
    exact mul_le_mul_of_nonneg_left (((fderiv ℝ φ (a+R•z)).le_opNorm (d•z)).trans
      (mul_le_mul (hDb _) hn (norm_nonneg _) hC)) (norm_nonneg _)

theorem actual_moving_short_weak_pairing (l:Fin 3) (φ:PhysSpace→ℝ)
    (hφ:ContDiff ℝ 1 φ) (hc:HasCompactSupport φ) (a v:PhysSpace)
    (r dr:ℝ→ℝ) (ε D:ℝ) (hε:0<ε) (hD:0≤D)
    (hr:∀ t∈ball (0:ℝ) ε,HasDerivAt r (dr t) t)
    (hb:∀ t∈ball (0:ℝ) ε,|dr t|≤D) (hR:0<r 0):
    HasDerivAt
      (fun t:ℝ=>∫ y,scaledShortProfile (r t) (r t)⁻¹ (fixedRadialH l) (a+t•v) y*φ y)
      ((∫ y,scaledShortProfile (r 0) (r 0)⁻¹ (fixedRadialH l) a y*fderiv ℝ φ y v)+
       dr 0*(∫ y,scaledShortProfile (r 0) (((r 0)⁻¹)^2) (fixedRadialD l) a y*φ y)) 0 := by
  have hh:=actual_short_affine_physical_pairing l φ hφ hc a v r dr ε D hε hD hr hb hR
  obtain ⟨hi,hj⟩:=actual_short_affine_test_linear_integrable (r 0) a v (dr 0) l φ hφ hc
  have he(z:PhysSpace):fixedRadialH l z*fderiv ℝ φ (a+r 0•z) (v+dr 0•z)=
      fixedRadialH l z*fderiv ℝ φ (a+r 0•z) v+
      fixedRadialH l z*fderiv ℝ φ (a+r 0•z) (dr 0•z):=by rw [map_add,mul_add]
  have hI(z:PhysSpace):fixedRadialH l z*fderiv ℝ φ (a+r 0•z) (dr 0•z)=
      dr 0*(fixedRadialH l z*fderiv ℝ φ (a+r 0•z) z):=by rw [map_smul,smul_eq_mul];ring
  convert hh using 1
  rw [actual_short_scaled_pair_integral _ hR,actual_short_radius_affine_identity _ hR a l φ hφ hc]
  simp_rw [he]
  rw [integral_add hi hj]
  simp_rw [hI,integral_const_mul]
  ring

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.actual_short_scaled_pair_integral
#print axioms NeutralFrohlichGram.actual_short_radius_affine_identity
#print axioms NeutralFrohlichGram.actual_moving_short_weak_pairing
