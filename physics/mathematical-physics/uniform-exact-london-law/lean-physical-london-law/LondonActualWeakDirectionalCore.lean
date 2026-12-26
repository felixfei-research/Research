import LondonActualWeakDirectional
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6500000
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

lemma london_continuous_compact_bound (F:E→ℝ)(hF:Continuous F)(hc:HasCompactSupport F):
    ∃C:ℝ,0≤C ∧ ∀x:E,‖F x‖≤C:=by
  obtain ⟨C0,hC0⟩:=hc.isCompact.exists_bound_of_continuousOn hF.continuousOn
  refine ⟨max 0 C0,le_max_left _ _,?_⟩
  intro x
  by_cases hx:x∈tsupport F
  · exact (hC0 x hx).trans (le_max_right _ _)
  · have hz:F x=0:=by
      by_contra h
      exact hx (subset_tsupport F h)
    rw [hz,norm_zero];exact le_max_left _ _

/-- A compact, continuous function with uniform directional Lipschitz
bound and a.e. classical directional derivative has that derivative
as its distributional derivative on the true physical Haar space. -/
theorem actual_london_weak_directional_of_compact
    (v:E)(F D:E→ℝ)(hF:Continuous F)(hC:HasCompactSupport F)
    (hInc:∃K:ℝ,0≤K ∧ ∀x:E,∀t:ℝ,‖F (x+t•v)-F x‖≤K*|t|)
    (hD:∀ᵐx ∂μ,HasDerivAt (fun t:ℝ=>F (x+t•v)) (D x) 0):
    londonWeakDirectional μ v F D:=by
  intro G hG hGC
  let Dg:=fun x:E=>deriv (fun t:ℝ=>G (x+t•v)) 0
  obtain ⟨K,hK,hKL⟩:=hInc
  obtain ⟨L,hLL⟩:=ContDiff.lipschitzWith_of_hasCompactSupport hGC hG (by norm_num)
  obtain ⟨C,_,hC0⟩:=london_continuous_compact_bound G hG.continuous hGC
  have hGL:∀x:E,∀t:ℝ,‖G (x+t•v)-G x‖≤((L:ℝ)*‖v‖)*|t|:=by
    intro x t
    have H:=hLL.norm_sub_le (x+t•v) x
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs t] at H
    convert H using 1;ring
  have hGD:∀x:E,HasDerivAt (fun t:ℝ=>G (x+t•v)) (Dg x) 0:=by
    intro x
    apply DifferentiableAt.hasDerivAt
    exact (hG.differentiable (by norm_num) _).comp 0 (by fun_prop)
  exact actual_london_weak_directional_ibp μ v F G D Dg hF hG.continuous
    (hF.integrable_of_hasCompactSupport hC) (hG.continuous.integrable_of_hasCompactSupport hGC) ⟨C,hC0⟩ hK (by positivity) hKL hGL hD (Eventually.of_forall hGD)

lemma london_compact_lipschitz_direction_inc (v:E)(F:E→ℝ)
    (hL:∃K:NNReal,LipschitzWith K F):
    ∃K:ℝ,0≤K ∧ ∀x:E,∀t:ℝ,‖F (x+t•v)-F x‖≤K*|t|:=by
  obtain ⟨K,hK⟩:=hL
  refine ⟨(K:ℝ)*‖v‖,by positivity,?_⟩
  intro x t
  have H:=hK.norm_sub_le (x+t•v) x
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs t] at H
  convert H using 1;ring

#print axioms actual_london_weak_directional_of_compact
end
end LondonLower
