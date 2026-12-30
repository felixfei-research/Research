import ASEP1DAmbientCylinderStopExpectation
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1200000
def vacancyFrontGoodSet (Q K R:ℕ):Set (ℤ→Bool):={η|solidNeighborhood Q η∧vacancyFrontClipped R η<(K:ℝ)}
theorem solidNeighborhood_measurable (Q:ℕ):MeasurableSet {η|solidNeighborhood Q η}:=by
  have H:{η|solidNeighborhood Q η}=⋂x:ℤ,if |x|≤(Q:ℤ) then {η|palmOccupation η x=true} else Set.univ:=by
    ext η
    simp only [Set.mem_setOf_eq,Set.mem_iInter,solidNeighborhood]
    constructor
    · intro h x;split_ifs with hx
      · exact h x hx
      · exact Set.mem_univ _
    · intro h x hx
      have H:=h x
      rw [if_pos hx] at H
      exact H
  rw [H]
  apply MeasurableSet.iInter
  intro x
  split_ifs
  · exact (palmOccupation_eval_measurable x) (measurableSet_singleton true)
  · exact MeasurableSet.univ
theorem vacancyFrontGoodSet_measurable (Q K R:ℕ):MeasurableSet (vacancyFrontGoodSet Q K R):=
  (solidNeighborhood_measurable Q).inter ((vacancyFrontClipped_measurable R) measurableSet_Iio)
theorem vacancyFrontGoodSet_support (Q K R:ℕ) (hQR:Q≤R):orderPhysicalSupport (R:ℤ) ((vacancyFrontGoodSet Q K R).indicator (fun _=>(1:ℝ))):=by
  intro η ξ h
  have hS:solidNeighborhood Q η↔solidNeighborhood Q ξ:=by
    unfold solidNeighborhood
    constructor <;> intro H x hx
    · rw [←h x (hx.trans (by exact_mod_cast hQR))];exact H x hx
    · rw [h x (hx.trans (by exact_mod_cast hQR))];exact H x hx
  have hF:=vacancyFrontClipped_support R η ξ h
  have hG:η∈vacancyFrontGoodSet Q K R↔ξ∈vacancyFrontGoodSet Q K R:=by unfold vacancyFrontGoodSet;rw [Set.mem_setOf_eq,Set.mem_setOf_eq,hS,hF]
  simp only [Set.indicator_apply,hG]
theorem solidNeighborhood_gapZero (Q:ℕ) (hQ:1≤Q) (η:ℤ→Bool) (hη:labTwoSided η) (hS:solidNeighborhood Q η):gapSequence η 0=0:=by
  have h:=hS 1 (by rw [abs_one];exact_mod_cast hQ)
  change nextGap η 0=0
  apply (nextGap_eq_iff η 0 (hasNext_of_unbounded η hη.1 0) 0).mpr
  refine ⟨?_,fun m hm=>by omega⟩
  simpa [palmOccupation,squeeze] using h
theorem anchorReady_of_notSolid (Q:ℕ) (η:ℤ→Bool) (hη:labTwoSided η)
    (hG:gapSequence η 0<Q) (hNS:¬solidNeighborhood Q η):η∈anchorReadySet Q:=by
  apply (anchorReadySet_exact Q η hη).mpr
  have hb:orderPosition η 1=(gapSequence η 0:ℤ)+1:=by have H:=orderPosition_step η 0;simpa [orderPosition_zero] using H
  unfold solidNeighborhood at hNS
  push_neg at hNS
  obtain ⟨v,hv,hv'⟩:=hNS
  exact ⟨hη,by rw [hb];omega,v,hv,by cases e:palmOccupation η v <;> simp_all⟩
#print axioms solidNeighborhood_measurable
#print axioms vacancyFrontGoodSet_measurable
#print axioms vacancyFrontGoodSet_support
#print axioms solidNeighborhood_gapZero
#print axioms anchorReady_of_notSolid
end
end ASEP1D
