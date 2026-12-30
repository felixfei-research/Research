import ASEP1DBulkMismatchMeshNull
import ASEPFiniteRangeMarkedPhysicalTagJump
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem finiteLeftWindow (f:NNReal→Site→Bool) (L:Site→Bool) (t:NNReal) (ht:0<t)
    (h:∀x:Site,∃l:NNReal,l<t∧∀v:NNReal,l<v→v<t→f v x=L x) (W:Finset Site):
    ∃l:NNReal,l<t∧∀v:NNReal,l<v→v<t→∀x∈W,f v x=L x:=by
  induction W using Finset.induction_on with
  | empty=>exact ⟨0,ht,fun _ _ _ _ hx=>False.elim (Finset.notMem_empty _ hx)⟩
  | @insert x W hx ih=>
    obtain ⟨l,hl,hW⟩:=ih
    obtain ⟨r,hr,hx'⟩:=h x
    refine ⟨max l r,max_lt hl hr,fun v hv hvt y hy=>?_⟩
    rcases Finset.mem_insert.mp hy with rfl|hy
    · exact hx' v ((le_max_right _ _).trans_lt hv) hvt
    · exact hW v ((le_max_left _ _).trans_lt hv) hvt y hy
theorem finiteRightWindow (f:NNReal→Site→Bool) (t:NNReal)
    (h:∀x:Site,∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→f v x=f t x) (W:Finset Site):
    ∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→∀x∈W,f v x=f t x:=by
  induction W using Finset.induction_on with
  | empty=>exact ⟨t+1,by exact lt_add_of_pos_right t (by norm_num),fun _ _ _ _ hx=>False.elim (Finset.notMem_empty _ hx)⟩
  | @insert x W hx ih=>
    obtain ⟨l,hl,hW⟩:=ih
    obtain ⟨r,hr,hx'⟩:=h x
    refine ⟨min l r,lt_min hl hr,fun v hv hvr y hy=>?_⟩
    rcases Finset.mem_insert.mp hy with rfl|hy
    · exact hx' v hv (hvr.trans_le (min_le_right _ _))
    · exact hW v hv (hvr.trans_le (min_le_left _ _)) y hy
theorem arrowUpdate_window_congr (a:ASEPFiniteRangeArrowMark) (η ξ:Site→Bool) (V:Finset Site)
    (h:∀y∈asepFiniteRangeArrowGateSupport a ∪ (V∪V.image (asepFiniteRangeArrowPermutation a)),η y=ξ y):
    ∀y∈V,asepFiniteRangeArrowUpdate a η y=asepFiniteRangeArrowUpdate a ξ y:=by
  have hg:=asepFiniteRangeArrowGateSupportCongr a η ξ (fun x hx=>h x (Finset.mem_union_left _ hx))
  intro y hy
  unfold asepFiniteRangeArrowUpdate
  rw [hg]
  split_ifs
  · exact h _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y,hy,rfl⟩)))
  · exact h _ (Finset.mem_union_right _ (Finset.mem_union_left _ hy))
theorem bulkMismatch_detected (D:Finset Site) (a:ASEPFiniteRangeMarkedRealTimePath D) (N:ℕ) (t l r:NNReal)
    (ht:0<t) (hN:t≤N) (hl:l<t) (hr:t<r) (x:Site) (V:Finset Site)
    (hbad:∀v w:NNReal,l<v→v<t→t≤w→w<r→
      asepFiniteRangeMarkedJointRegularization D a w∈bulkMismatch D x V (asepFiniteRangeMarkedJointRegularization D a v)):
    ∃M:ℕ,a∈bulkMismatch_eventualMesh D N M x V:=by
  obtain ⟨M,hM⟩:=actualPalmMarkedMeshStraddleEventually N t l r ht hN hl hr
  refine ⟨M,?_⟩
  unfold bulkMismatch_eventualMesh
  refine Set.mem_iInter.mpr fun n=>Set.mem_iInter.mpr fun hn=>?_
  obtain ⟨k,hkl,hkt,hkt',hkr⟩:=hM n hn
  unfold bulkMismatch_meshEvent
  exact Set.mem_iUnion.mpr ⟨k,hbad _ _ hkl hkt hkt' hkr⟩
#print axioms finiteLeftWindow
#print axioms finiteRightWindow
#print axioms arrowUpdate_window_congr
#print axioms bulkMismatch_detected
end
end ASEP1D
