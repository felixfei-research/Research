import ASEPFiniteRangeCycleInsideExpectation
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepFiniteRangeCycleOutsideExpectationSplit {ι:Type*} [Fintype ι]
    (v:ι↪Site) (K:Finset Site) (b:Site) (hK:∀i,v i∈K) (hb:¬∃i,v i=b) (ρ:ℝ) (F:ActualPalmObservable):
    letI:=asepFiniteRangeCycleOutsideSiteFintype v (K.erase b)
    asepFiniteRangeAbsoluteMaskExpectation K b ρ F=
      ∑n:ASEPFiniteRangeCycleOutsideSites v (K.erase b)→Bool,(actualBernoulliProductWeight ρ n:ℂ)*
        ∑m:ι→Bool,(actualBernoulliProductWeight ρ m:ℂ)*
        F (asepFiniteRangeAbsoluteTagDecode b (asepFiniteRangeCycleFill v (asepFiniteRangeCycleOutsideMask m) (asepFiniteRangeCycleOutsideTaggedLabels v K b n))):=by
  letI:=asepFiniteRangeCycleOutsideSiteFintype v (K.erase b)
  have H:asepFiniteRangeAbsoluteMaskExpectation K b ρ F=
    ∑m:ι→Bool,∑n:ASEPFiniteRangeCycleOutsideSites v (K.erase b)→Bool,
      (actualBernoulliProductWeight ρ m:ℂ)*(actualBernoulliProductWeight ρ n:ℂ)*
        F (asepFiniteRangeAbsoluteTagDecode b (asepFiniteRangeCycleFill v (asepFiniteRangeCycleOutsideMask m) (asepFiniteRangeCycleOutsideTaggedLabels v K b n))):=by
    unfold asepFiniteRangeAbsoluteMaskExpectation
    have H:=asepFiniteRangeBernoulliTransportSplit (asepFiniteRangeCycleOutsidePartition v K b hK hb) ρ
      (fun m=>F (asepFiniteRangeAbsoluteTagDecode b (asepFiniteRangeAbsoluteMaskLabels K b m)))
    simp_rw [←asepFiniteRangeCycleOutsideMaskFillExact v K b hK hb] at H
    convert H using 1 <;> congr 1 <;> ext x <;> try simp
    apply Finset.sum_congr
    · ext y;simp
    · intros;rfl
  rw [H,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  ring

#print axioms asepFiniteRangeCycleOutsideExpectationSplit
end
end ASEPTwoPin
