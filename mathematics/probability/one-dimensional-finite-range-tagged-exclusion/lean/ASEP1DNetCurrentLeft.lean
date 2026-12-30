import ASEP1DIntervalCountAdditivity
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
def netCurrentBefore (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (x:ℤ) (t:NNReal):ℤ:=
  if h:(cutCrossingTimes S a x t).Finite then ∑s∈h.toFinset,if s<t then currentAt S a s x else 0 else 0
theorem cutCrossingTimes_mono (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (x:ℤ) {v t:NNReal} (h:v≤t):
    cutCrossingTimes S a x v⊆cutCrossingTimes S a x t:=by
  intro s hs;exact ⟨hs.1,hs.2.1.trans h,hs.2.2⟩
theorem netCurrent_restrict (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (x:ℤ) {v t:NNReal} (h:v≤t)
    (hf:(cutCrossingTimes S a x t).Finite):
    actualNetCurrent S a x v=∑s∈hf.toFinset,if s≤v then currentAt S a s x else 0:=by
  let hv:=hf.subset (cutCrossingTimes_mono S a x h)
  have he:hv.toFinset=hf.toFinset.filter (fun s=>s≤v):=by
    ext s;simp only [Set.Finite.mem_toFinset,Finset.mem_filter,cutCrossingTimes,Set.mem_setOf_eq]
    constructor
    · rintro ⟨hs0,hsv,he⟩;exact ⟨⟨hs0,hsv.trans h,he⟩,hsv⟩
    · rintro ⟨⟨hs0,hst,he⟩,hsv⟩;exact ⟨hs0,hsv,he⟩
  unfold actualNetCurrent
  rw [dif_pos hv,he,Finset.sum_filter]
theorem finiteLeftPastWindow (J:Finset NNReal) (t:NNReal) (ht:0<t):
    ∃l:NNReal,l<t∧∀v:NNReal,l<v→v<t→∀s∈J,(s≤v↔s<t):=by
  induction J using Finset.induction_on with
  | empty=>exact ⟨0,ht,fun _ _ _ _ hs=>False.elim (Finset.notMem_empty _ hs)⟩
  | @insert s J hs ih=>
    obtain ⟨l,hl,hJ⟩:=ih
    by_cases hst:s<t
    · refine ⟨max l s,max_lt hl hst,fun v hv hvt u hu=>?_⟩
      rcases Finset.mem_insert.mp hu with rfl|hu
      · exact ⟨fun h=>h.trans_lt hvt,fun _=>(le_max_right _ _).trans hv.le⟩
      · exact hJ v ((le_max_left _ _).trans_lt hv) hvt u hu
    · refine ⟨l,hl,fun v hv hvt u hu=>?_⟩
      rcases Finset.mem_insert.mp hu with rfl|hu
      · exact ⟨fun h=>h.trans_lt hvt,fun h=>False.elim (hst h)⟩
      · exact hJ v hv hvt u hu
theorem netCurrentBefore_leftConstant (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (x:ℤ) (t:NNReal) (ht:0<t)
    (hf:(cutCrossingTimes S a x t).Finite):
    leftConstantAt (actualNetCurrent S a x) t (netCurrentBefore S a x t):=by
  obtain ⟨l,hl,hJ⟩:=finiteLeftPastWindow hf.toFinset t ht
  refine ⟨l,hl,fun v hv hvt=>?_⟩
  rw [netCurrent_restrict S a x hvt.le hf]
  unfold netCurrentBefore
  rw [dif_pos hf]
  apply Finset.sum_congr rfl
  intro s hs
  simp [hJ v hv hvt s hs]
theorem netCurrent_jump (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (x:ℤ) (t:NNReal) (ht:0<t)
    (hf:(cutCrossingTimes S a x t).Finite):
    actualNetCurrent S a x t-netCurrentBefore S a x t=currentAt S a t x:=by
  unfold actualNetCurrent netCurrentBefore
  rw [dif_pos hf,dif_pos hf,←Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single t]
  · simp
  · intro s hs hne
    have ht':s≤t:=((Set.Finite.mem_toFinset hf).mp hs).2.1
    simp [lt_of_le_of_ne ht' hne]
  · intro hn
    by_contra! hn'
    exact hn ((Set.Finite.mem_toFinset hf).mpr ((currentAt_crossing_iff S a x t t ht le_rfl).mp (by simpa using hn')))
#print axioms cutCrossingTimes_mono
#print axioms netCurrent_restrict
#print axioms finiteLeftPastWindow
#print axioms netCurrentBefore_leftConstant
#print axioms netCurrent_jump
end
end ASEP1D
