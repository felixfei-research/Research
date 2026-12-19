import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
open Set Metric MeasureTheory intervalIntegral
open scoped NNReal
namespace CriticalChargeJets

theorem actual_cauchy_jet_bound (f : ℂ→ℂ) (c : ℂ) (R : ℝ≥0) (hR : 0<R)
    (hf : DifferentiableOn ℂ f (closedBall c R)) {M : ℝ}
    (hM : ∀ z∈sphere c R, ‖f z‖≤M) (n : ℕ) :
    ‖iteratedDeriv n f c‖ ≤ (n.factorial:ℝ)*M*((R:ℝ)⁻¹)^n := by
  have hseries := hf.hasFPowerSeriesOnBall hR
  have hder := hseries.factorial_smul (n := n) (1:ℂ)
  simp only [← iteratedDeriv_eq_iteratedFDeriv] at hder
  have hcoeff := norm_cauchyPowerSeries_le f c R n
  have hcont : ContinuousOn (fun θ : ℝ => ‖f (circleMap c R θ)‖) (uIcc 0 (2*Real.pi)) := by
    apply ContinuousOn.norm
    refine hf.continuousOn.comp (continuous_circleMap _ _).continuousOn ?_
    intro θ hθ
    exact sphere_subset_closedBall (circleMap_mem_sphere c R.2 θ)
  have hInt : (∫ θ : ℝ in 0..2*Real.pi, ‖f (circleMap c R θ)‖) ≤ 2*Real.pi*M := by
    have hh := intervalIntegral.integral_mono_on Real.two_pi_pos.le hcont.intervalIntegrable
      (intervalIntegrable_const (μ := volume)) (fun θ _ => hM _ (circleMap_mem_sphere c R.2 θ))
    simpa [mul_comm,mul_left_comm,mul_assoc] using hh
  have hb : (2*Real.pi)⁻¹*(∫ θ : ℝ in 0..2*Real.pi, ‖f (circleMap c R θ)‖)≤M := by
    refine (mul_le_mul_of_nonneg_left hInt (by positivity)).trans_eq ?_
    field_simp
  change ‖cauchyPowerSeries f c R n‖ ≤ _ * |(R:ℝ)|⁻¹ ^ n at hcoeff
  rw [abs_of_nonneg (show 0≤(R:ℝ) from R.2)] at hcoeff
  have hC := hcoeff.trans (mul_le_mul_of_nonneg_right hb (by positivity : 0≤((R:ℝ)⁻¹)^n))
  have hApply :
      ‖cauchyPowerSeries f c R n (fun _ => (1:ℂ))‖ ≤ ‖cauchyPowerSeries f c R n‖ := by
    simpa using (cauchyPowerSeries f c R n).le_opNorm (fun _ => (1:ℂ))
  rw [← hder,← Nat.cast_smul_eq_nsmul ℂ,norm_smul,Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left (hApply.trans hC) (by positivity)).trans_eq (by ring)

end CriticalChargeJets
