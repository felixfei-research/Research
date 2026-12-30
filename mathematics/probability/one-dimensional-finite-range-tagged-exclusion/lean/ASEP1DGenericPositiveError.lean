import ASEP1DMeshStopGeneratorBound
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 8000000
theorem boundedPositiveError_integralZero {α:Type*} [MeasurableSpace α] (μ:Measure α) [IsFiniteMeasure μ]
    (X:ℕ→α→ℝ) (hM:∀n,AEStronglyMeasurable (X n) μ) (K:ℝ) (hK:0≤K)
    (hB:∀n,∀ᵐa∂μ,|X n a|≤K) (r:ℕ→ℝ) (hr:Tendsto r atTop (𝓝 0))
    (hE:∀ᵐa∂μ,∀ᶠn:ℕ in atTop,X n a≤r n):
    Tendsto (fun n=>∫a,max 0 (X n a) ∂μ) atTop (𝓝 0):=by
  let Y:=fun n a=>max 0 (X n a)
  have hYM(n:ℕ):AEStronglyMeasurable (Y n) μ:=(continuous_const.max continuous_id).comp_aestronglyMeasurable (hM n)
  have hYB(n:ℕ):∀ᵐa∂μ,‖Y n a‖≤K:=by
    filter_upwards [hB n] with a ha
    unfold Y
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_left _ _),max_le_iff]
    exact ⟨hK,(le_abs_self _).trans ha⟩
  have hYL:∀ᵐa∂μ,Tendsto (fun n=>Y n a) atTop (𝓝 0):=by
    filter_upwards [hE] with a ha
    have hm:Tendsto (fun n=>max 0 (r n)) atTop (𝓝 (max 0 0)):=tendsto_const_nhds.max hr
    rw [max_self] at hm
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hm (Eventually.of_forall fun n=>le_max_left _ _) (ha.mono fun n hn=>max_le_max le_rfl hn)
  have H:=tendsto_integral_of_dominated_convergence (fun _=>K) hYM (integrable_const K) hYB hYL
  simpa only [integral_zero] using H
#print axioms boundedPositiveError_integralZero
end
end ASEP1D
