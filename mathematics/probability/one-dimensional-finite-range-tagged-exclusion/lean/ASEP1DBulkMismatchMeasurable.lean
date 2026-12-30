import ASEP1DBulkMismatchTest
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3000000
theorem arrowUpdate_eval_measurable (D:Finset Site) (a:ASEPFiniteRangeArrowMark) (y:Site):
    Measurable (fun u:ASEPFiniteRangeMarkedState D=>asepFiniteRangeArrowUpdate a u.1 y):=by
  apply measurable_to_countable'
  intro b
  have h:ASEPFiniteRangeMarkedCylinderSet D {u:ASEPFiniteRangeMarkedState D|asepFiniteRangeArrowUpdate a u.1 y=b}:=by
    refine ⟨asepFiniteRangeArrowGateSupport a∪{y,asepFiniteRangeArrowPermutation a y},?_⟩
    intro η ξ c h
    have hg:asepFiniteRangeArrowGate a η=asepFiniteRangeArrowGate a ξ:=
      asepFiniteRangeArrowGateSupportCongr a η ξ (fun x hx=>h x (Finset.mem_union_left _ hx))
    change (asepFiniteRangeArrowUpdate a η y=b)↔(asepFiniteRangeArrowUpdate a ξ y=b)
    unfold asepFiniteRangeArrowUpdate
    rw [hg]
    split_ifs
    · change (η (asepFiniteRangeArrowPermutation a y)=b)↔(ξ (asepFiniteRangeArrowPermutation a y)=b)
      rw [h _ (Finset.mem_union_right _ (by simp))]
    · rw [h y (Finset.mem_union_right _ (by simp))]
  exact asepFiniteRangeMarkedCylinderSetMeasurable D _ h
theorem bulkMismatch_pairMeasurable (D:Finset Site) (x:Site) (V:Finset Site):
    MeasurableSet {q:ASEPFiniteRangeMarkedState D×ASEPFiniteRangeMarkedState D|q.2∈bulkMismatch D x V q.1}:=by
  let T:=ASEPFiniteRangeMarkedState D×ASEPFiniteRangeMarkedState D
  let A:Set T:={q|q.2.2=q.1.2}
  let B:Set T:={q|q.2.1 x≠q.1.1 x}
  let C:Set T:=⋂b:Site×Site,if b∈bulkCandidates D x then
      ⋃y:Site,if y∈V then {q:T|q.2.1 y≠asepFiniteRangeArrowUpdate (b.1,some b.2) q.1.1 y} else ∅
    else Set.univ
  have hA:MeasurableSet A:=by
    have he:A=⋂i:{z:Site//z∈D},{q:T|q.2.2 i=q.1.2 i}:=by
      ext q;change q.2.2=q.1.2↔_
      simp only [Set.mem_iInter,Set.mem_setOf_eq]
      exact ⟨fun h i=>congrFun h i,fun h=>funext h⟩
    rw [he];apply MeasurableSet.iInter
    intro i
    let f:T→ℕ×ℕ:=fun q=>(q.2.2 i,q.1.2 i)
    have hf:Measurable f:=((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)).prodMk ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst))
    exact hf (MeasurableSet.of_discrete (s:={b:ℕ×ℕ|b.1=b.2}))
  have hB:MeasurableSet B:=by
    let f:T→Bool×Bool:=fun q=>(q.2.1 x,q.1.1 x)
    have hf:Measurable f:=((measurable_pi_apply x).comp (measurable_fst.comp measurable_snd)).prodMk ((measurable_pi_apply x).comp (measurable_fst.comp measurable_fst))
    exact hf (MeasurableSet.of_discrete (s:={b:Bool×Bool|b.1≠b.2}))
  have hC:MeasurableSet C:=by
    unfold C
    apply MeasurableSet.iInter;intro b
    split_ifs
    · apply MeasurableSet.iUnion;intro y
      split_ifs
      · let f:T→Bool×Bool:=fun q=>(q.2.1 y,asepFiniteRangeArrowUpdate (b.1,some b.2) q.1.1 y)
        have hf:Measurable f:=((measurable_pi_apply y).comp (measurable_fst.comp measurable_snd)).prodMk ((arrowUpdate_eval_measurable D (b.1,some b.2) y).comp measurable_fst)
        exact hf (MeasurableSet.of_discrete (s:={b:Bool×Bool|b.1≠b.2}))
      · exact MeasurableSet.empty
    · exact MeasurableSet.univ
  have he:{q:ASEPFiniteRangeMarkedState D×ASEPFiniteRangeMarkedState D|q.2∈bulkMismatch D x V q.1}=A∩(B∩C):=by
    ext q
    change (q.2.2=q.1.2 ∧ q.2.1 x≠q.1.1 x ∧ _)↔_
    simp only [A,B,C,Set.mem_inter_iff,Set.mem_setOf_eq,Set.mem_iInter]
    apply and_congr_right;intro h
    apply and_congr_right;intro h'
    constructor
    · intro H b
      split_ifs with hb
      · obtain ⟨y,hy,he⟩:=H b hb
        exact Set.mem_iUnion.mpr ⟨y,by simpa [hy] using he⟩
      · simp
    · intro H b hb
      have hq:=H b
      rw [if_pos hb] at hq
      obtain ⟨y,hy⟩:=Set.mem_iUnion.mp hq
      by_cases hyV:y∈V
      · exact ⟨y,hyV,by simpa [hyV] using hy⟩
      · simp [hyV] at hy
  rw [he];exact hA.inter (hB.inter hC)
#print axioms arrowUpdate_eval_measurable
#print axioms bulkMismatch_pairMeasurable
end
end ASEP1D
