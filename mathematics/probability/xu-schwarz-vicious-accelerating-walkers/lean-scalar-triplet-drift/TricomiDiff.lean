import TricomiSmoothTail
import Mathlib.Analysis.Calculus.ParametricIntegral
open Real Set Filter MeasureTheory
open scoped ContDiff Topology
noncomputable section
namespace XuSchwarz

def gammaWeight (a t : ℝ) := exp (-t)*t^(a-1)

theorem gammaWeight_integrable {a : ℝ} (ha : 0<a) :
    IntegrableOn (gammaWeight a) (Ioi 0) := GammaIntegral_convergent ha

theorem gammaWeight_mul (a : ℝ) {t : ℝ} (ht : 0<t) :
    gammaWeight a t * t = gammaWeight (a+1) t := by
  unfold gammaWeight
  rw [mul_assoc]
  congr 1
  calc
    t^(a-1) * t = t^(a-1) * t^(1:ℝ) := by rw [rpow_one]
    _ = t^(a+1-1) := by rw [← rpow_add ht]; congr 1 <;> ring

theorem integral_gamma_deriv {a q : ℝ} (ha : 0<a) {f : ℝ → ℝ}
    (hF : Differentiable ℝ f) (hC : Continuous (deriv f))
    {C : ℝ} (hC' : ∀ x, |deriv f x| ≤ C)
    (hi : IntegrableOn (fun t => gammaWeight a t * f (q*t)) (Ioi 0)) :
    HasDerivAt (fun r : ℝ => ∫ t in Ioi 0, gammaWeight a t * f (r*t))
      (∫ t in Ioi 0, gammaWeight (a+1) t * deriv f (q*t)) q := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let H : ℝ → ℝ → ℝ := fun r t => gammaWeight a t * f (r*t)
  let HD : ℝ → ℝ → ℝ := fun r t => gammaWeight (a+1) t * deriv f (r*t)
  have hγ (b : ℝ) : ContinuousOn (gammaWeight b) (Ioi 0) :=
    continuous_neg.rexp.continuousOn.mul (fun t ht =>
      (continuousAt_id.rpow_const (Or.inl (ne_of_gt ht))).continuousWithinAt)
  have hM (r : ℝ) : AEStronglyMeasurable (H r) μ := by
    exact ((hγ a).mul (hF.continuous.comp (continuous_const.mul continuous_id)).continuousOn).aestronglyMeasurable measurableSet_Ioi
  have hD : AEStronglyMeasurable (HD q) μ := by
    exact ((hγ (a+1)).mul (hC.comp (continuous_const.mul continuous_id)).continuousOn).aestronglyMeasurable measurableSet_Ioi
  have HI : ∀ᵐ t ∂μ, t ∈ Ioi (0:ℝ) := ae_restrict_mem measurableSet_Ioi
  have hB : ∀ᵐ t ∂μ, ∀ r ∈ Metric.ball q (1:ℝ), ‖HD r t‖ ≤ C * gammaWeight (a+1) t := by
    filter_upwards [HI] with t ht
    intro r _
    have hf : 0 ≤ gammaWeight (a+1) t := mul_nonneg (exp_pos _).le (rpow_nonneg (le_of_lt ht) _)
    simp only [Real.norm_eq_abs,HD,abs_mul,abs_of_nonneg hf]
    rw [mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC' _) hf
  have hI : Integrable (fun t => C * gammaWeight (a+1) t) μ :=
    (gammaWeight_integrable (by linarith : 0 < a+1)).const_mul C
  have hD' : ∀ᵐ t ∂μ, ∀ r ∈ Metric.ball q (1:ℝ), HasDerivAt (fun u => H u t) (HD r t) r := by
    filter_upwards [HI] with t ht
    intro r _
    have R := (((hF (r*t)).hasDerivAt).comp r ((hasDerivAt_id r).mul_const t)).const_mul (gammaWeight a t)
    have Hcoeff : gammaWeight a t * (deriv f (r*t)*t) = gammaWeight (a+1) t * deriv f (r*t) := by
      rw [← gammaWeight_mul a ht]; ring
    simpa only [Function.comp_apply,id_eq,one_mul,H,HD,Hcoeff] using R
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (by norm_num : 0<(1:ℝ))
    (Eventually.of_forall hM) hi hD hB hI hD').2

#print axioms integral_gamma_deriv
end XuSchwarz
