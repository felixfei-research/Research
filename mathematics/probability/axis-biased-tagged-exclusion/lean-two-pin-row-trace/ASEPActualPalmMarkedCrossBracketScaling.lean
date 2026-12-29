import ASEPActualPalmMarkedWeightedDifferenceBracket
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

theorem actualPalmMarkedCrossBracketScaling (μ:Measure ActualPalmMarkedRealTimePath)
    (B C D:NNReal→ActualPalmMarkedRealTimePath→ℝ) (b c d:ℝ)
    (hB:∀S:NNReal,∀ε:ℝ,0<ε→Tendsto (fun T:ℝ=>μ {a|∃s:NNReal,s≤S∧ε < |T⁻¹*B (T*(s:ℝ)).toNNReal a-b*(s:ℝ)| }) atTop (𝓝 0))
    (hC:∀S:NNReal,∀ε:ℝ,0<ε→Tendsto (fun T:ℝ=>μ {a|∃s:NNReal,s≤S∧ε < |T⁻¹*C (T*(s:ℝ)).toNNReal a-c*(s:ℝ)| }) atTop (𝓝 0))
    (hD:∀S:NNReal,∀ε:ℝ,0<ε→Tendsto (fun T:ℝ=>μ {a|∃s:NNReal,s≤S∧ε < |T⁻¹*D (T*(s:ℝ)).toNNReal a-d*(s:ℝ)| }) atTop (𝓝 0)):
    ∀S:NNReal,∀ε:ℝ,0<ε→Tendsto (fun T:ℝ=>μ {a|∃s:NNReal,s≤S∧ε <
      |T⁻¹*((B (T*(s:ℝ)).toNNReal a+C (T*(s:ℝ)).toNNReal a-D (T*(s:ℝ)).toNNReal a)/2)-(b+c-d)/2*(s:ℝ)| }) atTop (𝓝 0):=by
  intro S ε hε
  let A:=fun T:ℝ=>{a|∃s:NNReal,s≤S∧ε/2 < |T⁻¹*B (T*(s:ℝ)).toNNReal a-b*(s:ℝ)| }
  let E:=fun T:ℝ=>{a|∃s:NNReal,s≤S∧ε/2 < |T⁻¹*C (T*(s:ℝ)).toNNReal a-c*(s:ℝ)| }
  let F:=fun T:ℝ=>{a|∃s:NNReal,s≤S∧ε/2 < |T⁻¹*D (T*(s:ℝ)).toNNReal a-d*(s:ℝ)| }
  have hL:Tendsto (fun T=>μ (A T)+μ (E T)+μ (F T)) atTop (𝓝 0):=by
    simpa using ((hB S (ε/2) (by positivity)).add (hC S (ε/2) (by positivity))).add (hD S (ε/2) (by positivity))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hL (Eventually.of_forall fun _=>zero_le _)
  filter_upwards [] with T
  apply le_trans (b:=μ ((A T∪E T)∪F T)) _ ((measure_union_le _ _).trans (add_le_add_right (measure_union_le _ _) _))
  apply measure_mono
  intro a ha
  obtain ⟨s,hs,hbad⟩:=ha
  let b':=T⁻¹*B (T*(s:ℝ)).toNNReal a-b*(s:ℝ)
  let c':=T⁻¹*C (T*(s:ℝ)).toNNReal a-c*(s:ℝ)
  let d':=T⁻¹*D (T*(s:ℝ)).toNNReal a-d*(s:ℝ)
  by_contra hn
  have hb':|b'|≤ε/2:=le_of_not_gt (fun h=>hn (Or.inl (Or.inl ⟨s,hs,h⟩)))
  have hc':|c'|≤ε/2:=le_of_not_gt (fun h=>hn (Or.inl (Or.inr ⟨s,hs,h⟩)))
  have hd':|d'|≤ε/2:=le_of_not_gt (fun h=>hn (Or.inr ⟨s,hs,h⟩))
  change ε < |T⁻¹*((B (T*(s:ℝ)).toNNReal a+C (T*(s:ℝ)).toNNReal a-D (T*(s:ℝ)).toNNReal a)/2)-(b+c-d)/2*(s:ℝ)| at hbad
  rw [show T⁻¹*((B (T*(s:ℝ)).toNNReal a+C (T*(s:ℝ)).toNNReal a-D (T*(s:ℝ)).toNNReal a)/2)-(b+c-d)/2*(s:ℝ)=(b'+c'-d')/2 by unfold b' c' d';ring,
    abs_div,abs_of_pos (by norm_num:0<(2:ℝ))] at hbad
  have H:=abs_sub_le (b'+c') 0 d'
  simp only [sub_zero,zero_sub,abs_neg] at H
  linarith [abs_add_le b' c']

#print axioms actualPalmMarkedCrossBracketScaling
end
end ASEPTwoPin
