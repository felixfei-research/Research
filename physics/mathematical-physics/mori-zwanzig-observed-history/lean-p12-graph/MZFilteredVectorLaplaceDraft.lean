import MZFilteredCausalClosedDraft
import MZStripLaplace

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace MZResidue
variable {I : Type*} [Fintype I]
local notation "E" => EuclideanSpace ℂ I

theorem vectorLaplace_input_integrable (f : ℝ → E) (B : ℝ)
    (hf : ContinuousOn f (Ioi 0)) (h : ∀ t>0, ‖f t‖≤B)
    (z : ℂ) (hz : 0<z.re) :
    IntegrableOn (fun t : ℝ => Complex.exp (-z*(t:ℂ)) • f t) (Ioi 0) := by
  apply ((integrableOn_exp_mul_Ioi (a := -z.re) (by linarith) 0).const_mul B).mono'
  · exact ((((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn).smul
      hf).aestronglyMeasurable measurableSet_Ioi)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_smul,Complex.norm_exp]
    simp only [Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (h t ht) (Real.exp_nonneg _)

theorem vectorLaplace_bound (f : ℝ → E) (B : ℝ)
    (hf : ContinuousOn f (Ioi 0)) (h : ∀ t>0, ‖f t‖≤B)
    (z : ℂ) (hz : 0<z.re) :
    ‖vectorLaplace f z‖ ≤ B/z.re := by
  have hi := vectorLaplace_input_integrable f B hf h z hz
  have hd := (integrableOn_exp_mul_Ioi (a := -z.re) (by linarith) 0).const_mul B
  unfold vectorLaplace
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ t in Ioi (0:ℝ), B * Real.exp (-z.re*t) := by
      apply integral_mono_ae hi.norm hd
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_smul,Complex.norm_exp]
      simp only [Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (h t ht) (Real.exp_nonneg _)
    _ = _ := by
      rw [integral_const_mul,integral_exp_mul_Ioi (a := -z.re) (by linarith)]
      simp [div_eq_mul_inv]

theorem vectorLaplace_component (f : ℝ → E) (B : ℝ)
    (hf : ContinuousOn f (Ioi 0)) (h : ∀ t>0, ‖f t‖≤B)
    (z : ℂ) (hz : 0<z.re) (i : I) :
    (vectorLaplace f z) i = laplace (fun t => f t i) z := by
  let L : E →L[ℂ] ℂ := EuclideanSpace.proj i
  change L (∫ t in Ioi (0:ℝ), Complex.exp (-z*(t:ℂ)) • f t) = _
  rw [← L.integral_comp_comm (vectorLaplace_input_integrable f B hf h z hz)]
  simp only [map_smul,smul_eq_mul,laplace, L]
  rfl

theorem vectorLaplace_analytic_actual (f : ℝ → E) (B : ℝ) (hB : 0≤B)
    (hf : ContinuousOn f (Ioi 0)) (h : ∀ t>0, ‖f t‖≤B) {z : ℂ} (hz : 0<z.re) :
    AnalyticAt ℂ (vectorLaplace f) z := by
  let L := PiLp.continuousLinearEquiv 2 ℂ (fun _ : I => ℂ)
  have hL : AnalyticAt ℂ (fun w => L (vectorLaplace f w)) z := by
    apply analyticAt_pi_iff.mpr
    intro i
    have hC : ContinuousOn (fun t : ℝ => f t i) (Ioi 0) :=
      (EuclideanSpace.proj i).continuous.comp_continuousOn hf
    have hd (t : ℝ) (ht : 0<t) : ‖f t i‖≤B*Real.exp (-(0:ℝ)*t) := by
      simp only [neg_zero,zero_mul,Real.exp_zero,mul_one]
      exact (PiLp.norm_apply_le (f t) i).trans (h t ht)
    have hi := laplace_analytic_halfplane (fun t => f t i) B 0 hC hB hd z (by simpa using hz)
    refine hi.congr ?_
    filter_upwards [(Complex.continuous_re.continuousAt.eventually (eventually_gt_nhds hz))] with w hw
    exact (vectorLaplace_component f B hf h w hw i).symm
  have hl : AnalyticAt ℂ (L.symm : (I → ℂ) → E) (L (vectorLaplace f z)) := L.symm.toContinuousLinearMap.analyticAt _
  exact (hl.comp (f := fun w : ℂ => L (vectorLaplace f w)) (x := z) hL).congr
    (Filter.Eventually.of_forall fun w => L.symm_apply_apply (vectorLaplace f w))

#print axioms vectorLaplace_analytic_actual
#print axioms vectorLaplace_bound
end MZResidue
