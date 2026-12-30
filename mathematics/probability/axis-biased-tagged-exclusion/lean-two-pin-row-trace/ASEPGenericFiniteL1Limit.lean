import ASEPFiniteRangeMarkedCylinderBracketScaledTimes
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepGenericFiniteL1Limit {Ω ι:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    (F:ι→ℕ→Ω→ℝ) (S:Finset ι)
    (hF:∀i∈S,∀n,Integrable (F i n) μ)
    (hL:∀i∈S,Tendsto (fun n=>∫a,|F i n a| ∂μ) atTop (𝓝 0)):
    Tendsto (fun n=>∫a,|∑i∈S,F i n a| ∂μ) atTop (𝓝 0):=by
  have hI:∀i∈S,∀n,Integrable (fun a=>|F i n a|) μ:=fun i hi n=>(hF i hi n).abs
  have H:Tendsto (fun n=>∑i∈S,∫a,|F i n a| ∂μ) atTop (𝓝 (∑i∈S,(0:ℝ))):=tendsto_finset_sum S hL
  simp only [Finset.sum_const_zero] at H
  apply squeeze_zero (fun _=>integral_nonneg fun _=>abs_nonneg _) _ H
  intro n
  have hi:Integrable (fun a=>∑i∈S,|F i n a|) μ:=integrable_finset_sum _ (fun i hi=>hI i hi n)
  have hS:Integrable (fun a=>|∑i∈S,F i n a|) μ:=by
    apply hi.mono'
    · simpa only [Real.norm_eq_abs] using (integrable_finset_sum _ (fun i hi=> hF i hi n)).aestronglyMeasurable.norm
    · exact Eventually.of_forall fun a=>by rw [Real.norm_eq_abs,abs_abs];exact abs_sum_le_sum_abs _ _
  calc
    _≤∫a,∑i∈S,|F i n a| ∂μ:=integral_mono hS hi fun a=>abs_sum_le_sum_abs _ _
    _=_:=integral_finset_sum _ (fun i hi=>hI i hi n)

#print axioms asepGenericFiniteL1Limit
end
end ASEPTwoPin
