import WassersteinFourierConvergence
import WassersteinGaussianShape

open MeasureTheory ProbabilityTheory Set Filter
open scoped MeasureTheory ENNReal NNReal Topology
noncomputable section
namespace HermiteGap
set_option maxHeartbeats 1200000

instance normalizedSum_prob (n : ℕ) : IsProbabilityMeasure (normalizedSumLaw n) := by
  unfold normalizedSumLaw
  exact Measure.isProbabilityMeasure_map (by fun_prop)

theorem gaussian_abs_nat_moment (b : ℝ) (hb : 0<b) (k : ℕ) :
    Integrable (fun u : ℝ => |u|^k*Real.exp (-b*u^2)) volume := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := b) (s := (k:ℝ)) hb
    (by exact lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg k))
  simpa [Real.norm_eq_abs,abs_mul,abs_pow,Real.abs_exp,neg_mul] using h.abs

theorem edgeDominator_integrable :
    Integrable (fun u : ℝ => Real.exp (-u^2/4)*edgePoly |u|) volume := by
  have h k : Integrable (fun u : ℝ => Real.exp (-u^2/4)*|u|^k) volume := by
    convert gaussian_abs_nat_moment (1/4) (by norm_num) k using 1
    ext u
    rw [mul_comm]
    congr 2
    ring
  have h0 : Integrable (fun u : ℝ => Real.exp (-u^2/4)*5) volume := by
    simpa using (h 0).mul_const 5
  convert (((((h0.add ((h 2).mul_const 4)).add ((h 3).mul_const 3)).add (h 5)).add
    ((h 6).mul_const 2)).add (h 7)) using 1
  ext u
  unfold edgePoly
  simp only [Pi.add_apply]
  ring

theorem cdfFourierErr_meas (n : ℕ) : Measurable (cdfFourierErr n) := by
  have h : Measurable (charFun (normalizedSumLaw n)) := measurable_charFun
  exact ((h.sub (by unfold gaussChar edgeLeading; fun_prop)).div measurable_const).div (by unfold iFreq; fun_prop)

theorem cdfFourierErr_integrable (n : ℕ) (hn : 0<n) : Integrable (cdfFourierErr n) volume :=
  edgeDominator_integrable.mono' (cdfFourierErr_meas n).aestronglyMeasurable
    (Filter.Eventually.of_forall (cdfFourierErr_dominated n hn))

theorem cdfFourierErr_normIntegral_tends_zero :
    Tendsto (fun n => ∫ u, ‖cdfFourierErr n u‖) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence
    (μ:=volume) (F:=fun n u => ‖cdfFourierErr (n+1) u‖) (f:=fun _ => (0:ℝ))
    (fun u => Real.exp (-u^2/4)*edgePoly |u|)
    (fun n => ((cdfFourierErr_meas (n+1)).norm).aestronglyMeasurable)
    edgeDominator_integrable
    (fun n => Filter.Eventually.of_forall fun u => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact cdfFourierErr_dominated _ (by omega) _)
    (Filter.Eventually.of_forall fun u => (cdfFourierErr_pointwise u).comp (tendsto_add_atTop_nat 1))
  rw [integral_zero] at h
  exact (tendsto_add_atTop_iff_nat 1).mp h

end HermiteGap
