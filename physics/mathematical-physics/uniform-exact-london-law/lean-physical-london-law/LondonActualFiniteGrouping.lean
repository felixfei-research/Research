import LondonActualPartitionWeights
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6500000
set_option linter.unusedSectionVars false

variable {S:Type*} [Fintype S] [LinearOrder S]

abbrev LondonBinLabel:=ℤ×(Fin 3→ℤ)

abbrev LondonRealizedBins (g:S→LondonBinLabel):={k:LondonBinLabel//k∈Finset.univ.image g}
def londonRealizedBin (g:S→LondonBinLabel)(i:S):LondonRealizedBins g:=
    ⟨g i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩

/-- Finite realized group set for the R17 geometric grouping; each
physical fiber has at most N sites, so its exact once-per-pair
index type has at most N² elements, uniform in atom count.
The retained weight is exactly the original geometric retention
sum, not an approximation or user-imposed new grouping. -/
theorem actual_london_realized_grouping (μ:Measure LondonSpace)[IsAddHaarMeasure μ]
    {ε:ℝ}(hε:0<ε):
    ∃N:ℕ,∀(y:S→LondonSpace){R:ℝ},0<R→
      (∀i:S,∃j:S,j≠i)→(∀i j:S,i≠j→R≤dist (y i) (y j))→
      ∃g:S→LondonBinLabel,
        (∀k:LondonRealizedBins g,Fintype.card (LondonOrderedPair (LondonGroupSites (londonRealizedBin g) k))≤N^2) ∧
        (1-ε)*londonWeight (fun i j=>dist (y i) (y j))≤londonPartitionPairWeight (londonRealizedBin g) y:=by
  obtain ⟨N,hN⟩:=actual_london_uniform_bounded_grouping (S:=S) μ hε
  refine ⟨N,?_⟩
  intro y R hR hOther hsep
  obtain ⟨g,hCard,hInternal⟩:=hN y hR hOther hsep
  refine ⟨g,?_,?_⟩
  · intro k
    let q:=londonRealizedBin g
    obtain ⟨i,_,hi⟩:=Finset.mem_image.mp k.2
    have hq:q i=k:=Subtype.ext hi
    have hCardFiber:Fintype.card (LondonGroupSites q k)≤N:=by
      rw [←hq,Fintype.card_subtype]
      have hEq:(Finset.univ.filter (fun j:S=>q j=q i))=(Finset.univ.filter (fun j=>g j=g i)):=by
        ext j
        simp only [Finset.mem_filter,Finset.mem_univ,true_and]
        exact ⟨fun h=>congrArg Subtype.val h,fun h=>Subtype.ext h⟩
      rw [hEq]
      exact hCard i
    have H:=Fintype.card_subtype_le (fun p:LondonGroupSites q k×LondonGroupSites q k=>p.1<p.2)
    rw [Fintype.card_prod] at H
    exact H.trans (by rw [pow_two];gcongr)
  · rw [(actual_london_partition_pair_weight (londonRealizedBin g) y).1]
    have hEq:∀i j:S,londonRealizedBin g i=londonRealizedBin g j↔g i=g j:=
      fun i j=>⟨fun h=>congrArg Subtype.val h,fun h=>Subtype.ext h⟩
    simp_rw [hEq]
    exact hInternal

#print axioms actual_london_realized_grouping
end
end LondonLower
