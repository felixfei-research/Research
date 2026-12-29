import ASEPFiniteRangeCycleWeightedSectorAggregate
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

def asepFiniteRangeAbsoluteMaskExpectation (K:Finset Site) (b:Site) (ρ:ℝ) (F:ActualPalmObservable):ℂ:=
  ∑m:({x:Site//x∈K.erase b})→Bool,(actualBernoulliProductWeight ρ m:ℂ)*F (asepFiniteRangeAbsoluteTagDecode b (asepFiniteRangeAbsoluteMaskLabels K b m))

theorem asepFiniteRangeCycleInsideExpectationSplit {ι:Type*} [Fintype ι]
    (v:ι↪Site) (K:Finset Site) (hK:∀i,v i∈K) (ρ:ℝ) (F:ι→ActualPalmObservable):
    letI:=asepFiniteRangeCycleOutsideSiteFintype v K
    (∑t,asepFiniteRangeAbsoluteMaskExpectation K (v t) ρ (F t))=
      ∑n:ASEPFiniteRangeCycleOutsideSites v K→Bool,(actualBernoulliProductWeight ρ n:ℂ)*
        ∑t:ι,∑m:({j:ι//j≠t})→Bool,(actualBernoulliProductWeight ρ m:ℂ)*
        F t (asepFiniteRangeAbsoluteTagDecode (v t) (asepFiniteRangeCycleFill v (asepFiniteRangeCycleInsideMask t m) (asepFiniteRangeCycleOutsideMaskLabels v K n))):=by
  letI:=asepFiniteRangeCycleOutsideSiteFintype v K
  have H(t:ι):asepFiniteRangeAbsoluteMaskExpectation K (v t) ρ (F t)=
      ∑m:({j:ι//j≠t})→Bool,∑n:ASEPFiniteRangeCycleOutsideSites v K→Bool,
        (actualBernoulliProductWeight ρ m:ℂ)*(actualBernoulliProductWeight ρ n:ℂ)*
        F t (asepFiniteRangeAbsoluteTagDecode (v t) (asepFiniteRangeCycleFill v (asepFiniteRangeCycleInsideMask t m) (asepFiniteRangeCycleOutsideMaskLabels v K n))):=by
    unfold asepFiniteRangeAbsoluteMaskExpectation
    have H:=asepFiniteRangeBernoulliTransportSplit (asepFiniteRangeCycleInsidePartition v K hK t) ρ
      (fun m=>F t (asepFiniteRangeAbsoluteTagDecode (v t) (asepFiniteRangeAbsoluteMaskLabels K (v t) m)))
    simp_rw [←asepFiniteRangeCycleInsideMaskFillExact v K hK t] at H
    convert H using 1 <;> congr 1 <;> ext x <;> simp
    apply Finset.sum_congr
    · ext y;simp
    · intros;rfl
  simp_rw [H]
  have hswap(t:ι): (∑m:({j:ι//j≠t})→Bool,∑n:ASEPFiniteRangeCycleOutsideSites v K→Bool,
        (actualBernoulliProductWeight ρ m:ℂ)*(actualBernoulliProductWeight ρ n:ℂ)*
        F t (asepFiniteRangeAbsoluteTagDecode (v t) (asepFiniteRangeCycleFill v (asepFiniteRangeCycleInsideMask t m) (asepFiniteRangeCycleOutsideMaskLabels v K n))))=
      ∑n:ASEPFiniteRangeCycleOutsideSites v K→Bool,∑m:({j:ι//j≠t})→Bool,
        (actualBernoulliProductWeight ρ m:ℂ)*(actualBernoulliProductWeight ρ n:ℂ)*
        F t (asepFiniteRangeAbsoluteTagDecode (v t) (asepFiniteRangeCycleFill v (asepFiniteRangeCycleInsideMask t m) (asepFiniteRangeCycleOutsideMaskLabels v K n))):=Finset.sum_comm
  simp_rw [hswap]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro m _
  ring

#print axioms asepFiniteRangeCycleInsideExpectationSplit
end
end ASEPTwoPin
