import ZwartWindowAverage
import Mathlib.MeasureTheory.Integral.Prod

open Set Filter MeasureTheory intervalIntegral
open scoped ENNReal Topology
namespace ZwartFixed
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω]

def pathTimeReward (Y : ℝ→Ω→ℝ) (T : ℝ) (ω : Ω) := ∫ t in 0..T, Y t ω

structure ExcursionBlocks (Y : ℝ→Ω→ℝ) (ω : Ω) (d w B : ℝ) where
  clock : ℕ→ℝ
  rewards : ℕ→ℝ
  index : ℝ→ℕ
  clock_monotone : Monotone clock
  clock_slln : Tendsto (fun n=>clock n/(n:ℝ)) atTop (𝓝 d)
  reward_slln : Tendsto (fun n=>rewards n/(n:ℝ)) atTop (𝓝 w)
  interval : ∀ T≥0, clock (index T)≤T ∧ T<clock (index T+1)
  last : ∀ T≥0, |pathTimeReward Y T ω-rewards (index T)|≤B*(clock (index T+1)-clock (index T))

theorem regenerative_window_average (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : ℝ→Ω→ℝ) (hY : Measurable (Function.uncurry Y))
    (d w B : ℝ) (hd : 0<d) (hB : 0≤B) (hbound : ∀ t ω, |Y t ω|≤B)
    (hBlock : ∀ᵐ ω ∂μ, Nonempty (ExcursionBlocks Y ω d w B)) :
    Tendsto (windowAverage (fun t=>∫ ω,Y t ω ∂μ)) atTop (𝓝 (w/d)) := by
  let f := fun T ω => pathTimeReward Y T ω/T
  have he (T : ℝ) :
      windowAverage (fun t=>∫ ω,Y t ω ∂μ) T=∫ ω,f T ω ∂μ := by
    letI : IsFiniteMeasure (volume.restrict (uIoc 0 T)) := ⟨by
      rw [Measure.restrict_apply_univ,Set.uIoc,Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    have hi : Integrable (Function.uncurry Y) ((volume.restrict (uIoc 0 T)).prod μ) := by
      apply Integrable.of_bound hY.aestronglyMeasurable B
      exact Filter.Eventually.of_forall (fun x=>by simpa [Real.norm_eq_abs,Function.uncurry] using hbound x.1 x.2)
    unfold windowAverage
    rw [intervalIntegral_integral_swap hi,div_eq_mul_inv,← MeasureTheory.integral_mul_const]
    rfl
  have hm : ∀ᶠ T : ℝ in atTop, AEStronglyMeasurable (f T) μ := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    have hm' : Measurable (fun ω => ∫ t in 0..T,Y t ω) := by
      simp only [integral_of_le hT.le]
      exact (hY.stronglyMeasurable.integral_prod_left (μ:=volume.restrict (Ioc 0 T))).measurable
    exact (hm'.div_const _).aestronglyMeasurable
  have hDom : ∀ᶠ T : ℝ in atTop, ∀ᵐ ω ∂μ, ‖f T ω‖≤B := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    refine Filter.Eventually.of_forall fun ω=> ?_
    have hMeas : Measurable (fun t=>Y t ω) := hY.comp (measurable_id.prodMk measurable_const)
    have hInt := intervalBoundedIntegral _ hMeas (fun t=>hbound t ω) 0 T
    have h := (abs_integral_le_integral_abs hT.le (f:=fun t=>Y t ω)).trans
      (integral_mono_on hT.le (by simpa [Real.norm_eq_abs] using hInt.norm)
        (intervalIntegrable_const (c:=B)) (fun t _ =>hbound t ω))
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at h
    change ‖(∫ t in 0..T,Y t ω)/T‖ ≤ B
    rw [norm_div, Real.norm_of_nonneg hT.le,Real.norm_eq_abs,div_le_iff₀ hT]
    linarith only [h]
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun T=>f T ω) atTop (𝓝 (w/d)) := by
    filter_upwards [hBlock] with ω h
    obtain ⟨H⟩ := h
    exact clock_ratio_from_block_slln H.clock H.rewards (fun T=>pathTimeReward Y T ω) H.index d w B hd hB
      H.clock_slln H.reward_slln H.clock_monotone H.interval H.last
  have hD := tendsto_integral_filter_of_dominated_convergence (fun _=> B) hm hDom (integrable_const B) hlim
  have h' : Tendsto (fun T=>∫ ω,f T ω ∂μ) atTop (𝓝 (w/d)) := by simpa using hD
  exact h'.congr (fun T=>(he T).symm)
end
end ZwartFixed
