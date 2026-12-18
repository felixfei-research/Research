import WassersteinVectorLp
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

open MeasureTheory ProbabilityTheory Set Filter
open scoped MeasureTheory ENNReal NNReal Topology
noncomputable section
namespace HermiteGap

theorem eLpNorm_zero_of_eventually_bounded {α} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {p : ℝ≥0∞} (hp : p≠0) (hp' : p≠∞) (F : ℕ → α→ℝ) (M : ℝ) (hM : 0≤M)
    (hm : ∀ᶠ n in atTop, Measurable (F n))
    (hB : ∀ᶠ n in atTop, ∀ z, |F n z|≤M)
    (hlim : ∀ z, Tendsto (fun n => F n z) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (F n) p μ) atTop (𝓝 0) := by
  have hr : 0<p.toReal := ENNReal.toReal_pos hp hp'
  have C := tendsto_lintegral_filter_of_dominated_convergence
    (μ := μ) (l := atTop) (F := fun n z => ‖F n z‖ₑ ^ p.toReal) (f := fun _ => 0)
    (fun _ => ENNReal.ofReal M ^ p.toReal)
    (hm.mono fun n hn => (hn.enorm.pow_const _))
    (hB.mono fun n hn => .of_forall fun z =>
      ENNReal.rpow_le_rpow (by simpa [Real.enorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal (hn z)) hr.le)
    (by rw [lintegral_const]; exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hr.le ENNReal.ofReal_ne_top) (measure_ne_top _ _))
    (.of_forall fun z => by
      have A := (continuous_enorm.tendsto (0:ℝ)).comp (hlim z)
      have B := A.ennrpow_const p.toReal
      simpa [ENNReal.zero_rpow_of_pos hr] using B)
  have D := C.ennrpow_const (1/p.toReal)
  simp only [lintegral_zero] at D
  rw [ENNReal.zero_rpow_of_pos (one_div_pos.mpr hr)] at D
  simpa only [eLpNorm_eq_lintegral_rpow_enorm hp hp',one_div] using D

end HermiteGap
