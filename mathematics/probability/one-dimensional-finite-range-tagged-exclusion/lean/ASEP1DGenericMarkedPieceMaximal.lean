import ASEP1DGenericMarkedPieceMartingale
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1700000
theorem markedPieceMartingale_right (E:Finset Site) (M:ℕ→NNReal→ASEPFiniteRangeMarkedRealTimePath E→ℝ) (a:ASEPFiniteRangeMarkedRealTimePath E)
    (hR:∀(i:ℕ)(t:ℝ),0≤t→Tendsto (fun v:ℝ=>M i v.toNNReal a) (𝓝[≥] t) (𝓝 (M i t.toNNReal a)))
    (τ:ℕ→NNReal) (n:ℕ) (t:ℝ) (ht:0≤t):
    Tendsto (fun v:ℝ=>markedPieceMartingale E M τ n v.toNNReal a) (𝓝[≥] t) (𝓝 (markedPieceMartingale E M τ n t.toNNReal a)):=by
  unfold markedPieceMartingale
  apply tendsto_finset_sum
  intro i hi
  let c:=fun v:ℝ=>(labTimeClip (τ i) (τ (i+1)) v.toNNReal:ℝ)
  have hcm:Monotone c:=by
    intro v w hvw
    unfold c labTimeClip
    exact NNReal.coe_le_coe.mpr (max_le_max le_rfl (min_le_min (Real.toNNReal_le_toNNReal hvw) le_rfl))
  have hcc:Continuous c:=by
    unfold c labTimeClip
    exact NNReal.continuous_coe.comp (continuous_const.max (continuous_real_toNNReal.min continuous_const))
  have hcn:0≤c t:=NNReal.coe_nonneg _
  have hcT:Tendsto c (𝓝[≥] t) (𝓝[≥] c t):=by
    apply tendsto_inf.mpr
    refine ⟨hcc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,tendsto_principal.mpr ?_⟩
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact hcm hv
  have H: Tendsto (fun v:ℝ=>M i (labTimeClip (τ i) (τ (i+1)) v.toNNReal) a) (𝓝[≥] t) (𝓝 (M i (labTimeClip (τ i) (τ (i+1)) t.toNNReal) a)):=by
    have HH:=(hR i (c t) hcn).comp hcT
    simpa only [Function.comp_def,c,Real.toNNReal_coe] using HH
  exact H.sub tendsto_const_nhds
theorem markedPieceMartingale_maximal (E:Finset Site) (μ:Measure (ASEPFiniteRangeMarkedRealTimePath E)) [IsProbabilityMeasure μ]
    (M:ℕ→NNReal→ASEPFiniteRangeMarkedRealTimePath E→ℝ) (hM:∀i,asepFiniteRangeMarkedNaturalMartingaleProperty E μ (M i))
    (hL:∀i t,MemLp (M i t) 2 μ)
    (hR:∀ᵐa∂μ,∀(i:ℕ)(t:ℝ),0≤t→Tendsto (fun v:ℝ=>M i v.toNNReal a) (𝓝[≥] t) (𝓝 (M i t.toNNReal a)))
    (τ:ℕ→NNReal) (hτ:Monotone τ) (n:ℕ) (ε:ℝ) (hε:0<ε):
    μ {a|∃t:NNReal,t≤τ n∧ε < |markedPieceMartingale E M τ n t a|}≤
    ENNReal.ofReal ((∑i∈Finset.range n,∫a,(M i (τ (i+1)) a-M i (τ i) a)^2∂μ)/ε^2):=by
  let F:=markedPieceMartingale E M τ n
  let T:=τ n
  let A:=actualPalmDenseMaximalTimes T
  obtain ⟨times,he⟩:=(actualPalmDenseMaximalTimesCountable T).exists_eq_range (show A.Nonempty from ⟨⟨T,le_rfl⟩,Or.inr rfl⟩)
  have hF:=markedPieceMartingale_natural E μ M hM hL τ hτ n
  have hL':∀t,MemLp (F t) 2 μ:=markedPieceMartingale_memLp2 E μ M hL τ n
  have hMar:∀t:{s:NNReal//s≤T},∀B,@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast E t.1) B→∫a in B,F T a-F t.1 a∂μ=0:=by
    intro t B hB
    rw [integral_sub (hF.2.1 T).integrableOn (hF.2.1 t.1).integrableOn,hF.2.2 _ _ t.2 B hB,sub_self]
  have H:=actualPalmL2CountableTimeMaximal μ (fun t:{s:NNReal//s≤T}=>asepFiniteRangeMarkedNaturalPast E t.1)
    (fun t u htu=>asepFiniteRangeMarkedNaturalPastMono E (show t.1≤u.1 from htu)) (fun t=>asepFiniteRangeMarkedNaturalPastLE E _)
    (fun t=>F t.1) (F T) (fun t=>hL' t.1) (hL' T) (fun t=>hF.1 t.1) hMar ε hε times
  have hH:μ {a|∃t:NNReal,t≤T∧ε < |F t a| }≤μ {a|∃j:ℕ,ε < |F (times j).1 a| }:=by
    apply measure_mono_ae
    filter_upwards [hR] with a hr ha
    have hfr:∀t:ℝ,0≤t→Tendsto (fun v:ℝ=>F v.toNNReal a) (𝓝[≥] t) (𝓝 (F t.toNNReal a)):=fun t ht=>markedPieceMartingale_right E M a hr τ n t ht
    obtain ⟨s,hs,h⟩:=(actualPalmDenseMaximalTimesHit F a T ε hfr).mp ha
    rw [he] at hs
    obtain ⟨j,rfl⟩:=hs
    exact ⟨j,h⟩
  apply hH.trans
  rw [markedPieceMartingale_terminalEnergy E μ M hM hL τ hτ n] at H
  exact H
#print axioms markedPieceMartingale_right
#print axioms markedPieceMartingale_maximal
end
end ASEP1D
