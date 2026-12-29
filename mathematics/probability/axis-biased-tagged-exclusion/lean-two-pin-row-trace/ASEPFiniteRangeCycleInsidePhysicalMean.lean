import ASEPFiniteRangeCycleInsideMaskSplit
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepFiniteRangeCycleInsidePhysicalMean {ι:Type*} [Fintype ι]
    (v:ι↪Site) (K:Finset Site) (hK:∀i,v i∈K) (t:ι)
    (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (F:ActualPalmObservable) (hF:actualPalmObservableSupport (asepFiniteRangeAbsoluteRelativeSites K (v t)) F)
    (M:ℝ) (hM:∀η,‖F η‖≤M):
    letI:=asepFiniteRangeCycleOutsideSiteFintype v K
    actualPalmSupMean ρ hρ hρ1 (actualPalmSupLocalObservable _ F hF M hM)=
      ∑m:({i:ι//i≠t})→Bool,∑n:ASEPFiniteRangeCycleOutsideSites v K→Bool,
        (actualBernoulliProductWeight ρ m:ℂ)*(actualBernoulliProductWeight ρ n:ℂ)*
          F (asepFiniteRangeAbsoluteTagDecode (v t) (asepFiniteRangeCycleFill v (asepFiniteRangeCycleInsideMask t m) (asepFiniteRangeCycleOutsideMaskLabels v K n))):=by
  letI:=asepFiniteRangeCycleOutsideSiteFintype v K
  rw [asepFiniteRangeAbsoluteMaskMean]
  have H:=asepFiniteRangeBernoulliTransportSplit (asepFiniteRangeCycleInsidePartition v K hK t) ρ
    (fun m=>F (asepFiniteRangeAbsoluteTagDecode (v t) (asepFiniteRangeAbsoluteMaskLabels K (v t) m)))
  simp_rw [←asepFiniteRangeCycleInsideMaskFillExact v K hK t] at H
  convert H using 1 <;> congr 1 <;> ext x <;> simp
  apply Finset.sum_congr
  · ext y;simp
  · intros;rfl

#print axioms asepFiniteRangeCycleInsidePhysicalMean
end
end ASEPTwoPin
