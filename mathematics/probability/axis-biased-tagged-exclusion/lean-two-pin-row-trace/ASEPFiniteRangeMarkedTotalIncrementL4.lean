import ASEPFiniteRangeMarkedIncrementFourthMoment
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
theorem asepFiniteRangeMarkedTotalIncrementFourthIntegrable (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
(s t:NNReal) (hst:s≤t):
    Integrable (fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>(asepFiniteRangeMarkedTotalIncrement D a s t:ℝ)^4)
      (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp):=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  let f:=fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>(asepFiniteRangeMarkedTotalIncrement D a s t:ℝ)^4
  let g:=fun m:ℕ=>fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>(((min (asepFiniteRangeMarkedTotalIncrement D a s t) m)^4:ℕ):ℝ)
  have hm:Measurable (fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>asepFiniteRangeMarkedTotalIncrement D a s t):=asepFiniteRangeMarkedTotalIncrementMeasurable D s t
  have hf:Measurable f:=((measurable_of_countable (fun n:ℕ=>(n:ℝ))).comp hm).pow_const 4
  have hg:∀m,Measurable (g m):=fun m=>(measurable_of_countable (fun q:ℕ=>(((min q m)^4:ℕ):ℝ))).comp hm
  have hi:∀m,Integrable (g m) μ:=fun m=>Integrable.of_bound (hg m).stronglyMeasurable.aestronglyMeasurable ((m:ℝ)^4)
    (Eventually.of_forall fun a=>by unfold g;rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)];exact_mod_cast pow_le_pow_left' (min_le_right _ _) 4)
  have hmono:Monotone (fun m=>fun a=>ENNReal.ofReal (g m a)):=by
    intro m k h a
    apply ENNReal.ofReal_le_ofReal
    unfold g;exact_mod_cast pow_le_pow_left' (min_le_min_left _ h) 4
  have hsup:∀a,ENNReal.ofReal (f a)=⨆m,ENNReal.ofReal (g m a):=by
    intro a
    apply le_antisymm
    · apply le_iSup_of_le (asepFiniteRangeMarkedTotalIncrement D a s t)
      simp [f,g]
    · apply iSup_le
      intro m;apply ENNReal.ofReal_le_ofReal;unfold f g;exact_mod_cast pow_le_pow_left' (min_le_left _ _) 4
  refine ⟨hf.stronglyMeasurable.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have he:(∫⁻a,ENNReal.ofReal ‖f a‖ ∂μ)=∫⁻a,⨆m,ENNReal.ofReal (g m a) ∂μ:=by
    apply lintegral_congr
    intro a;rw [Real.norm_eq_abs,abs_of_nonneg (by unfold f;positivity),hsup]
  rw [he,lintegral_iSup (μ:=μ) (f:=fun m a=>ENNReal.ofReal (g m a)) (fun m=>ENNReal.measurable_ofReal.comp (hg m)) hmono]
  apply lt_of_le_of_lt (iSup_le fun m=>?_) (ENNReal.ofReal_lt_top (r:=256*Real.exp ((∑i∈D,p i)*((t:ℝ)-(s:ℝ)))))
  exact asepFiniteRangeMarkedIncrementFourthTruncPathLIntegral D ρ hρ hρ1 p hp m s t hst

theorem asepFiniteRangeMarkedTotalIncrementFourthMeanBound (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
(s t:NNReal) (hst:s≤t):
    (∫a,(asepFiniteRangeMarkedTotalIncrement D a s t:ℝ)^4 ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)≤
      256*Real.exp ((∑i∈D,p i)*((t:ℝ)-(s:ℝ))):=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  let f:=fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>(asepFiniteRangeMarkedTotalIncrement D a s t:ℝ)^4
  let g:=fun m:ℕ=>fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>(((min (asepFiniteRangeMarkedTotalIncrement D a s t) m)^4:ℕ):ℝ)
  have hm:Measurable (fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>asepFiniteRangeMarkedTotalIncrement D a s t):=asepFiniteRangeMarkedTotalIncrementMeasurable D s t
  have hf:Measurable f:=((measurable_of_countable (fun n:ℕ=>(n:ℝ))).comp hm).pow_const 4
  have hg:∀m,Measurable (g m):=fun m=>(measurable_of_countable (fun q:ℕ=>(((min q m)^4:ℕ):ℝ))).comp hm
  have hi:∀m,Integrable (g m) μ:=fun m=>Integrable.of_bound (hg m).stronglyMeasurable.aestronglyMeasurable ((m:ℝ)^4)
    (Eventually.of_forall fun a=>by unfold g;rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)];exact_mod_cast pow_le_pow_left' (min_le_right _ _) 4)
  have hmono:Monotone (fun m=>fun a=>ENNReal.ofReal (g m a)):=by
    intro m k h a
    apply ENNReal.ofReal_le_ofReal
    unfold g;exact_mod_cast pow_le_pow_left' (min_le_min_left _ h) 4
  have hsup:∀a,ENNReal.ofReal (f a)=⨆m,ENNReal.ofReal (g m a):=by
    intro a
    apply le_antisymm
    · apply le_iSup_of_le (asepFiniteRangeMarkedTotalIncrement D a s t)
      simp [f,g]
    · apply iSup_le
      intro m;apply ENNReal.ofReal_le_ofReal;unfold f g;exact_mod_cast pow_le_pow_left' (min_le_left _ _) 4
  have hI:Integrable f μ:=asepFiniteRangeMarkedTotalIncrementFourthIntegrable D ρ hρ hρ1 p hp s t hst
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  change ENNReal.ofReal (∫a,f a ∂μ)≤_
  rw [ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun a=>by unfold f;positivity)]
  simp_rw [hsup]
  rw [lintegral_iSup (μ:=μ) (f:=fun m a=>ENNReal.ofReal (g m a)) (fun m=>ENNReal.measurable_ofReal.comp (hg m)) hmono]
  exact iSup_le fun m=>asepFiniteRangeMarkedIncrementFourthTruncPathLIntegral D ρ hρ hρ1 p hp m s t hst

#print axioms asepFiniteRangeMarkedTotalIncrementFourthIntegrable
#print axioms asepFiniteRangeMarkedTotalIncrementFourthMeanBound
end
end ASEPTwoPin
