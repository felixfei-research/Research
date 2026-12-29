import ASEPFiniteRangeCycleInsidePhysicalMean
import ASEPFiniteRangeCyclePhysicalArrowIncrement
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepFiniteRangeCycleOutsidePhysicalMean {ι:Type*} [Fintype ι]
    (v:ι↪Site) (K:Finset Site) (b:Site) (hK:∀i,v i∈K) (hb:¬∃i,v i=b)
    (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (F:ActualPalmObservable) (hF:actualPalmObservableSupport (asepFiniteRangeAbsoluteRelativeSites K b) F)
    (M:ℝ) (hM:∀η,‖F η‖≤M):
    letI:=asepFiniteRangeCycleOutsideSiteFintype v (K.erase b)
    actualPalmSupMean ρ hρ hρ1 (actualPalmSupLocalObservable _ F hF M hM)=
      ∑m:ι→Bool,∑n:ASEPFiniteRangeCycleOutsideSites v (K.erase b)→Bool,
        (actualBernoulliProductWeight ρ m:ℂ)*(actualBernoulliProductWeight ρ n:ℂ)*
          F (asepFiniteRangeAbsoluteTagDecode b (asepFiniteRangeCycleFill v (asepFiniteRangeCycleOutsideMask m) (asepFiniteRangeCycleOutsideTaggedLabels v K b n))):=by
  letI:=asepFiniteRangeCycleOutsideSiteFintype v (K.erase b)
  rw [asepFiniteRangeAbsoluteMaskMean]
  have H:=asepFiniteRangeBernoulliTransportSplit (asepFiniteRangeCycleOutsidePartition v K b hK hb) ρ
    (fun m=>F (asepFiniteRangeAbsoluteTagDecode b (asepFiniteRangeAbsoluteMaskLabels K b m)))
  simp_rw [←asepFiniteRangeCycleOutsideMaskFillExact v K b hK hb] at H
  convert H using 1 <;> congr 1 <;> ext x <;> try simp
  apply Finset.sum_congr
  · ext y;simp
  · intros;rfl

#print axioms asepFiniteRangeCycleOutsidePhysicalMean
end
end ASEPTwoPin
