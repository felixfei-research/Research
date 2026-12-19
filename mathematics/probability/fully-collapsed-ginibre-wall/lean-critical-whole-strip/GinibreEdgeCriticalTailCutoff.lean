import GinibreEdgeCriticalTailMode
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open MeasureTheory Filter Set
open scoped Topology Real SchwartzMap ContDiff
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 1600000

def edgeTailCut (s v : ℝ) : ℝ := Real.smoothTransition (v-(s-1))

lemma edgeTailCut_contDiff (s : ℝ) : ContDiff ℝ ∞ (edgeTailCut s) :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

lemma edgeTailCut_zero {s v : ℝ} (hv : v ≤ s-1) : edgeTailCut s v = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hv)

lemma edgeTailCut_one {s v : ℝ} (hv : s ≤ v) : edgeTailCut s v = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma edgeTailCut_bounds (s v : ℝ) : 0 ≤ edgeTailCut s v ∧ edgeTailCut s v ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

lemma edgeTailCut_deriv_zero_left {s v : ℝ} (hv : v < s-1) :
    deriv (edgeTailCut s) v = 0 := by
  have he : edgeTailCut s =ᶠ[𝓝 v] fun _ => 0 := by
    filter_upwards [Iio_mem_nhds hv] with x hx
    exact edgeTailCut_zero (le_of_lt hx)
  rw [he.deriv_eq,deriv_const]

lemma edgeTailCut_deriv_zero_right {s v : ℝ} (hv : s < v) :
    deriv (edgeTailCut s) v = 0 := by
  have he : edgeTailCut s =ᶠ[𝓝 v] fun _ => 1 := by
    filter_upwards [Ioi_mem_nhds hv] with x hx
    exact edgeTailCut_one (le_of_lt hx)
  rw [he.deriv_eq,deriv_const]

lemma edgeTailCut_deriv_continuous (s : ℝ) : Continuous (deriv (edgeTailCut s)) :=
  (contDiff_infty_iff_deriv.mp (edgeTailCut_contDiff s)).2.continuous

lemma edgeTailCut_deriv_bounded (s : ℝ) : ∃ M : ℝ, 0 ≤ M ∧
    ∀ v : ℝ, |deriv (edgeTailCut s) v| ≤ M := by
  have hct : Continuous (fun v => |deriv (edgeTailCut s) v|) :=
    (edgeTailCut_deriv_continuous s).abs
  obtain ⟨m,hm,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (show s-1 ≤ s by linarith)) hct.continuousOn
  refine ⟨|deriv (edgeTailCut s) m|,abs_nonneg _,fun v => ?_⟩
  by_cases h₁ : v < s-1
  · rw [edgeTailCut_deriv_zero_left h₁,abs_zero]
    positivity
  by_cases h₂ : s < v
  · rw [edgeTailCut_deriv_zero_right h₂,abs_zero]
    positivity
  exact hmax ⟨le_of_not_gt h₁,le_of_not_gt h₂⟩

lemma edgeTail_realSchwartz_mul_integrable (f g : 𝓢(ℝ,ℝ)) :
    Integrable (fun x => f x*g x) :=
  (SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℝ) g.hasTemperateGrowth f).integrable

lemma edgeTail_integrable_bounded_mul {d : ℝ → ℝ} (hd : Continuous d)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ u, |d u| ≤ M)
    {g : ℝ → ℝ} (hg : Integrable g) : Integrable (fun u => d u*g u) := by
  apply Integrable.mono (hg.norm.const_mul M) (hd.aestronglyMeasurable.mul hg.aestronglyMeasurable)
  filter_upwards [] with u
  change ‖d u*g u‖ ≤ ‖M*‖g u‖‖
  rw [norm_mul,norm_mul,Real.norm_eq_abs (d u),Real.norm_of_nonneg hM,
    Real.norm_of_nonneg (norm_nonneg (g u))]
  exact mul_le_mul_of_nonneg_right (hbound u) (norm_nonneg _)

lemma edgeTail_schwartzWeight (f : 𝓢(ℝ,ℝ)) : ∃ g : 𝓢(ℝ,ℝ), ∀ v, g v = f v*v := by
  refine ⟨SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℝ)
    (ContinuousLinearMap.id ℝ ℝ).hasTemperateGrowth f, ?_⟩
  intro v
  rfl

#print axioms edgeTailCut_deriv_bounded
end
end GinibreWall
