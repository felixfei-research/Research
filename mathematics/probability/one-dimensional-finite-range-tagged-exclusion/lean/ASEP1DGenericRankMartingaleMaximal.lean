import ASEP1DHeightRankInversion
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2000000
theorem rankGenericMartingale_maximal (E:Finset Site) (μ:Measure (ASEPFiniteRangeMarkedRealTimePath E)) [IsProbabilityMeasure μ]
    (M:NNReal→ASEPFiniteRangeMarkedRealTimePath E→ℝ) (hM:asepFiniteRangeMarkedNaturalMartingaleProperty E μ M)
    (hL:∀t,MemLp (M t) 2 μ)
    (hR:∀ᵐa∂μ,∀t:ℝ,0≤t→Tendsto (fun v:ℝ=>M v.toNNReal a) (𝓝[≥] t) (𝓝 (M t.toNNReal a)))
    (T:NNReal) (ε:ℝ) (hε:0<ε):
    μ {a|∃t:NNReal,t≤T∧ε < |M t a|}≤ENNReal.ofReal ((∫a,(M T a)^2∂μ)/ε^2):=by
  let A:=actualPalmDenseMaximalTimes T
  obtain ⟨times,he⟩:=(actualPalmDenseMaximalTimesCountable T).exists_eq_range (show A.Nonempty from ⟨⟨T,le_rfl⟩,Or.inr rfl⟩)
  have hMar:∀t:{s:NNReal//s≤T},∀B,@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast E t.1) B→∫a in B,M T a-M t.1 a∂μ=0:=by
    intro t B hB
    rw [integral_sub (hM.2.1 T).integrableOn (hM.2.1 t.1).integrableOn,hM.2.2 _ _ t.2 B hB,sub_self]
  have H:=actualPalmL2CountableTimeMaximal μ (fun t:{s:NNReal//s≤T}=>asepFiniteRangeMarkedNaturalPast E t.1)
    (fun t u htu=>asepFiniteRangeMarkedNaturalPastMono E (show t.1≤u.1 from htu)) (fun t=>asepFiniteRangeMarkedNaturalPastLE E _)
    (fun t=>M t.1) (M T) (fun t=>hL t.1) (hL T) (fun t=>hM.1 t.1) hMar ε hε times
  have hH:μ {a|∃t:NNReal,t≤T∧ε < |M t a| }≤μ {a|∃j:ℕ,ε < |M (times j).1 a| }:=by
    apply measure_mono_ae
    filter_upwards [hR] with a hr ha
    obtain ⟨s,hs,h⟩:=(actualPalmDenseMaximalTimesHit M a T ε hr).mp ha
    rw [he] at hs
    obtain ⟨j,rfl⟩:=hs
    exact ⟨j,h⟩
  exact hH.trans H
#print axioms rankGenericMartingale_maximal
end
end ASEP1D
