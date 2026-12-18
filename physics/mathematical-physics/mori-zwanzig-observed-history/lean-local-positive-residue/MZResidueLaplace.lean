import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith

open Set Metric Filter MeasureTheory
open scoped Topology
namespace MZResidue

noncomputable def laplace (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ t in Ioi (0:ℝ), Complex.exp (-z*(t:ℂ))*f t

theorem laplace_analytic_halfplane (f : ℝ → ℂ) (M γ : ℝ)
    (hf : ContinuousOn f (Ioi 0)) (hM : 0≤M)
    (hd : ∀ t>0, ‖f t‖ ≤ M*Real.exp (-γ*t)) :
    AnalyticOnNhd ℂ (laplace f) {z | -γ<z.re} := by
  apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const Complex.continuous_re)
  intro z hz
  change -γ<z.re at hz
  let ε := (z.re+γ)/2
  have hε : 0<ε := by dsimp [ε]; linarith
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let F (w : ℂ) (t : ℝ) := Complex.exp (-w*(t:ℂ))*f t
  let F' (w : ℂ) (t : ℝ) := (-(t:ℂ))*Complex.exp (-w*(t:ℂ))*f t
  have ht : ∀ᵐ t ∂μ, 0<t := ae_restrict_mem measurableSet_Ioi
  have hfCont (w : ℂ) : AEStronglyMeasurable (F w) μ := by
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    unfold F
    exact ((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).continuousOn.mul hf)
  have hf'Cont : AEStronglyMeasurable (F' z) μ := by
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    unfold F'
    exact ((Complex.continuous_ofReal.neg.continuousOn).mul
      ((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).continuousOn)).mul hf
  have hA : Integrable (fun t => M*Real.exp (-ε*t)) μ := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=0) (b:=ε)
      (by norm_num) le_rfl hε
    simpa only [Real.rpow_zero,Real.rpow_one,one_mul,neg_mul] using h.const_mul M
  have hB : Integrable (fun t => M*(t*Real.exp (-ε*t))) μ := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=1) (b:=ε)
      (by norm_num) le_rfl hε
    simpa only [Real.rpow_one,neg_mul] using h.const_mul M
  have hF (w : ℂ) (hw : w∈ball z ε) (t : ℝ) (ht : 0<t) :
      ‖F w t‖ ≤ M*Real.exp (-ε*t) := by
    have hr : |(w-z).re|≤‖w-z‖ := Complex.abs_re_le_norm _
    rw [Metric.mem_ball,dist_eq_norm] at hw
    have hlow : ε≤w.re+γ := by
      have hh := neg_abs_le ((w-z).re)
      rw [Complex.sub_re] at hh hr
      dsimp [ε] at hw ⊢
      linarith
    calc
      ‖F w t‖ = Real.exp (-w.re*t)*‖f t‖ := by
        simp [F, norm_mul,Complex.norm_exp,Complex.mul_re]
      _ ≤ Real.exp (-w.re*t)*(M*Real.exp (-γ*t)) :=
        mul_le_mul_of_nonneg_left (hd t ht) (Real.exp_nonneg _)
      _ = M*Real.exp ((-(w.re+γ))*t) := by rw [show -(w.re+γ)*t = -w.re*t+ -γ*t by ring,Real.exp_add]; ring
      _ ≤ M*Real.exp (-ε*t) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hM
  have hFint : Integrable (F z) μ := by
    apply hA.mono' (hfCont z)
    filter_upwards [ht] with t ht
    exact hF z (mem_ball_self hε) t ht
  have hFb : ∀ᵐ t ∂μ, ∀ w∈ball z ε, ‖F' w t‖ ≤ M*(t*Real.exp (-ε*t)) := by
    filter_upwards [ht] with t ht
    intro w hw
    have hfact : F' w t = (-(t:ℂ))*F w t := by unfold F' F; ring
    rw [hfact,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
    simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left (hF w hw t ht) ht.le
  have hfd : ∀ᵐ t ∂μ, ∀ w∈ball z ε, HasDerivAt (F · t) (F' w t) w := by
    filter_upwards [] with t
    intro w _
    have harg : HasDerivAt (fun z : ℂ => -z*(t:ℂ)) (-(t:ℂ)) w := by
      simpa using ((hasDerivAt_id w).neg.mul_const (t:ℂ))
    convert (harg.cexp.mul_const (f t)) using 1 <;> simp only [F',F] <;> ring
  exact ((hasDerivAt_integral_of_dominated_loc_of_deriv_le hε
    (Eventually.of_forall hfCont) hFint hf'Cont hFb hB hfd).2.differentiableAt).differentiableWithinAt

end MZResidue
