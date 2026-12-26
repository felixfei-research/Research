import NeutralFrohlichActualScaledWeakDivergence
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Actual weak differentiation of the translated singular short vector:
move the test by translation, not the generally non-L² spatial derivative
of h. Every scalar pairing is a genuine integrable Lebesgue integral. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators
namespace NeutralFrohlichGram

lemma actual_fixed_H_integrable (l:Fin 3):Integrable (fixedRadialH l) volume := by
  obtain ⟨hχ,_,hcut,hχb,_,_⟩:=actual_unit_cutoff_properties
  apply (radial_core_majorant_integrable.const_mul coulombPrefactor).mono'
    (unit_radial_H_measurable _ hχ l).aestronglyMeasurable
  have hne : ∀ᵐ x:PhysSpace ∂volume,x≠0 := by rw [ae_iff];simp
  filter_upwards [hne] with x hx
  rw [Real.norm_eq_abs]
  exact le_of_tendsto ((regularized_radial_H_tendsto actualUnitCutoff l x hx).abs)
    (Eventually.of_forall fun n=>regularized_radial_H_dominated _ (radial_eps_pos n)
      actualUnitCutoff hcut hχb l x hx)

theorem actual_compact_test_global_bounds (φ:PhysSpace→ℝ)
    (hφ:ContDiff ℝ 1 φ) (hc:HasCompactSupport φ):
    ∃ C:ℝ,0≤C ∧ (∀ y,‖φ y‖≤C) ∧ (∀ y,‖fderiv ℝ φ y‖≤C) := by
  have h1 := hc.isCompact.isBounded
  obtain ⟨C,hC⟩ : BddAbove ((fun x=>‖φ x‖) '' tsupport φ) :=
    hc.isCompact.bddAbove_image hφ.continuous.norm.continuousOn
  have hd := hc.fderiv ℝ
  obtain ⟨D,hD⟩ : BddAbove ((fun x=>‖fderiv ℝ φ x‖) '' tsupport (fderiv ℝ φ)) :=
    hd.isCompact.bddAbove_image (contDiff_one_iff_fderiv.mp hφ).2.norm.continuousOn
  refine ⟨max 0 (max C D),le_max_left _ _,?_,?_⟩
  · intro y
    by_cases hy:y∈tsupport φ
    · exact (hC ⟨y,hy,rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
    · have hz:φ y=0:=by by_contra hn;exact hy (subset_closure hn)
      simp only [hz,norm_zero]
      exact le_max_left _ _
  · intro y
    by_cases hy:y∈tsupport (fderiv ℝ φ)
    · exact (hD ⟨y,hy,rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _))
    · have hz:fderiv ℝ φ y=0:=by by_contra hn;exact hy (subset_closure hn)
      simp only [hz,norm_zero]
      exact le_max_left _ _

/-- Translation derivative of a genuine L¹ profile paired with a compact
C¹ test, with no derivative assumption on the profile itself. -/
theorem actual_L1_test_translation_derivative (f:PhysSpace→ℝ) (hf:Integrable f volume)
    (φ:PhysSpace→ℝ) (hφ:ContDiff ℝ 1 φ) (hc:HasCompactSupport φ)
    (a v:PhysSpace) (R:ℝ) :
    HasDerivAt (fun t:ℝ=>∫ z,f z*φ (a+t•v+R•z))
      (∫ z,f z*fderiv ℝ φ (a+R•z) v) 0 := by
  obtain ⟨C,hC,hφb,hDb⟩:=actual_compact_test_global_bounds φ hφ hc
  let F := fun (t:ℝ) (z:PhysSpace)=>f z*φ (a+t•v+R•z)
  let F' := fun (t:ℝ) (z:PhysSpace)=>f z*fderiv ℝ φ (a+t•v+R•z) v
  have hF : ∀ t,AEStronglyMeasurable (F t) volume := by
    intro t
    exact hf.aestronglyMeasurable.mul (hφ.continuous.comp (by fun_prop)).aestronglyMeasurable
  have hD : ∀ t,AEStronglyMeasurable (F' t) volume := by
    intro t
    exact hf.aestronglyMeasurable.mul
      (((contDiff_one_iff_fderiv.mp hφ).2.comp (by fun_prop)).clm_apply continuous_const).aestronglyMeasurable
  have h0:Integrable (F 0) volume := by
    apply (hf.norm.const_mul C).mono' (hF 0)
    apply Eventually.of_forall
    intro z
    rw [show F 0 z=f z*φ (a+(0:ℝ)•v+R•z) from rfl,norm_mul,mul_comm C]
    exact mul_le_mul_of_nonneg_left (hφb _) (norm_nonneg _)
  have hB : ∀ᵐ z ∂(volume:Measure PhysSpace),∀ t∈ball (0:ℝ) 1,
      ‖F' t z‖≤(C*‖v‖)*‖f z‖ := by
    apply Eventually.of_forall
    intro z t ht
    have h:=((fderiv ℝ φ (a+t•v+R•z)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hDb _) (norm_nonneg _))
    rw [show F' t z=f z*fderiv ℝ φ (a+t•v+R•z) v from rfl,norm_mul,mul_comm (C*‖v‖)]
    exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
  have hDiff : ∀ᵐ z ∂(volume:Measure PhysSpace),∀ t∈ball (0:ℝ) 1,
      HasDerivAt (fun s=>F s z) (F' t z) t := by
    apply Eventually.of_forall
    intro z t ht
    have hg : HasDerivAt (fun s:ℝ=>a+s•v+R•z) v t := by
      simpa using (((hasDerivAt_id t).smul_const v).const_add a).add_const (R•z)
    exact (((hφ.differentiable le_rfl _).hasFDerivAt.comp_hasDerivAt t hg).const_mul (f z))
  obtain ⟨_,h⟩:=hasDerivAt_integral_of_dominated_loc_of_deriv_le zero_lt_one
    (Eventually.of_forall hF) h0 (hD 0) hB (hf.norm.const_mul (C*‖v‖)) hDiff
  simpa [F,F'] using h

theorem actual_short_translate_pairing (R:ℝ) (hR:0<R) (a v:PhysSpace)
    (l:Fin 3) (φ:PhysSpace→ℝ) (hφ:ContDiff ℝ 1 φ) (hc:HasCompactSupport φ) :
    HasDerivAt
      (fun t:ℝ=>∫ y,scaledShortProfile R R⁻¹ (fixedRadialH l) (a+t•v) y*φ y)
      (∫ y,scaledShortProfile R R⁻¹ (fixedRadialH l) a y*
        fderiv ℝ φ y v) 0 := by
  have h1:=actual_L1_test_translation_derivative (fixedRadialH l) (actual_fixed_H_integrable l) φ hφ hc a v R
  have h2:=h1.const_mul (R^2)
  have hScale (b:PhysSpace) (G:PhysSpace→ℝ) :
      (∫ y,scaledShortProfile R R⁻¹ (fixedRadialH l) b y * G y) =
      R^2*(∫ z,fixedRadialH l z * G (radialAffine R b z)) := by
    let P := fun z=>fixedRadialH l z*G (radialAffine R b z)
    have he (y:PhysSpace):scaledShortProfile R R⁻¹ (fixedRadialH l) b y*G y =
        R⁻¹*P (R⁻¹•(y-b)) := by
      unfold P scaledShortProfile
      rw [radial_affine_inverse R hR b y]
      ring
    simp_rw [he,integral_const_mul,translated_physical_scale_integral R hR]
    have hh:R⁻¹*R^3=R^2:=by field_simp [hR.ne']
    rw [←mul_assoc,hh]
  convert h2 using 1
  · funext t
    rw [hScale]
    rfl
  · rw [hScale]
    rfl

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.actual_fixed_H_integrable
#print axioms NeutralFrohlichGram.actual_compact_test_global_bounds
#print axioms NeutralFrohlichGram.actual_L1_test_translation_derivative
#print axioms NeutralFrohlichGram.actual_short_translate_pairing
