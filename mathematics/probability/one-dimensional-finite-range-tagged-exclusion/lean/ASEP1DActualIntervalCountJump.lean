import ASEP1DFiniteJumpSum
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
def labIntervalCount (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (x y:ℤ) (t:NNReal):ℤ:=
  orderedIntervalCount (actualLabOccupation S a t) x y
theorem finiteLabLeftWindow (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal) (ht:0<t)
    (h:∀x:ℤ,∃b,leftConstantAt (fun v=>actualLabOccupation S a v x) t b) (V:Finset ℤ):
    ∃l:NNReal,l<t∧∀v:NNReal,l<v→v<t→∀x∈V,actualLabOccupation S a v x=labLeft S a t x:=by
  induction V using Finset.induction_on with
  | empty=>exact ⟨0,ht,fun _ _ _ _ hx=>False.elim (Finset.notMem_empty _ hx)⟩
  | @insert x V hx ih=>
    obtain ⟨l,hl,hV⟩:=ih
    obtain ⟨r,hr,hx'⟩:=localLeftValue_constant _ _ (h x)
    refine ⟨max l r,max_lt hl hr,fun v hv hvt y hy=>?_⟩
    rcases Finset.mem_insert.mp hy with rfl|hy
    · exact hx' v ((le_max_right _ _).trans_lt hv) hvt
    · exact hV v ((le_max_left _ _).trans_lt hv) hvt y hy
theorem finiteLabRightWindow (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal)
    (h:∀x:ℤ,∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→actualLabOccupation S a v x=actualLabOccupation S a t x) (V:Finset ℤ):
    ∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→∀x∈V,actualLabOccupation S a v x=actualLabOccupation S a t x:=by
  induction V using Finset.induction_on with
  | empty=>exact ⟨t+1,by exact lt_add_of_pos_right t (by norm_num),fun _ _ _ _ hx=>False.elim (Finset.notMem_empty _ hx)⟩
  | @insert x V hx ih=>
    obtain ⟨l,hl,hV⟩:=ih
    obtain ⟨r,hr,hx'⟩:=h x
    refine ⟨min l r,lt_min hl hr,fun v hv hvr y hy=>?_⟩
    rcases Finset.mem_insert.mp hy with rfl|hy
    · exact hx' v hv (hvr.trans_le (min_le_right _ _))
    · exact hV v hv (hvr.trans_le (min_le_left _ _)) y hy
theorem labInterval_leftConstant (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (x y:ℤ) (t:NNReal) (ht:0<t)
    (h:∀x:ℤ,∃b,leftConstantAt (fun v=>actualLabOccupation S a v x) t b):
    leftConstantAt (labIntervalCount S a x y) t (orderedIntervalCount (labLeft S a t) x y):=by
  obtain ⟨l,hl,hV⟩:=finiteLabLeftWindow S a t ht h (Finset.Ioc (min x y) (max x y))
  refine ⟨l,hl,fun v hv hvt=>?_⟩
  unfold labIntervalCount orderedIntervalCount
  apply Finset.sum_congr rfl
  intro z hz
  unfold occupationInt
  rw [hV v hv hvt z hz]
theorem labInterval_rightConstant (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (x y:ℤ) (t:NNReal)
    (h:∀x:ℤ,∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→actualLabOccupation S a v x=actualLabOccupation S a t x):
    ∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→labIntervalCount S a x y v=labIntervalCount S a x y t:=by
  obtain ⟨r,hr,hV⟩:=finiteLabRightWindow S a t h (Finset.Ioc (min x y) (max x y))
  refine ⟨r,hr,fun v hv hvr=>?_⟩
  unfold labIntervalCount orderedIntervalCount
  apply Finset.sum_congr rfl
  intro z hz
  unfold occupationInt
  rw [hV v hv hvr z hz]
theorem noLegalArrow_if_unchanged (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal)
    (h:actualLabOccupation S a t=labLeft S a t):¬∃q:ℤ×ℤ,legalArrowAt S a t q.1 q.2:=by
  rintro ⟨⟨u,z⟩,he⟩
  have H:=legalArrow_departure S a t u z he
  rw [h,he.2.2.1] at H
  contradiction
theorem labInterval_jumpDelta (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (x y:ℤ) (t:NNReal) (ht:0<t)
    (hL:∀x:ℤ,∃b,leftConstantAt (fun v=>actualLabOccupation S a v x) t b)
    (h:actualLabOccupation S a t=labLeft S a t∨∃u z:ℤ,legalArrowAt S a t u z):
    jumpDeltaInt (labIntervalCount S a x y) t=currentAt S a t x-currentAt S a t y:=by
  unfold jumpDeltaInt
  rw [localLeftValue_eq _ _ (labInterval_leftConstant S a x y t ht hL)]
  rcases h with he|⟨u,z,he⟩
  · have hn:=noLegalArrow_if_unchanged S a t he
    unfold currentAt labIntervalCount
    rw [dif_neg hn,dif_neg hn,he];simp
  · rw [currentAt_legal S a t x u z he,currentAt_legal S a t y u z he]
    unfold labIntervalCount
    rw [he.2.2.2.2]
    exact localCutConservation (labLeft S a t) u (u+z) x y he.2.2.1 he.2.2.2.1
theorem currentAt_crossing_iff (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (x:ℤ) (T t:NNReal) (ht:0<t) (htT:t≤T):
    currentAt S a t x≠0↔t∈cutCrossingTimes S a x T:=by
  constructor
  · intro h
    unfold currentAt at h
    split_ifs at h with he <;> try contradiction
    exact ⟨ht,htT,_,_,Classical.choose_spec he,h⟩
  · rintro ⟨_,_,u,z,he,hc⟩
    rwa [currentAt_legal S a t x u z he]
#print axioms finiteLabLeftWindow
#print axioms finiteLabRightWindow
#print axioms labInterval_leftConstant
#print axioms labInterval_rightConstant
#print axioms noLegalArrow_if_unchanged
#print axioms labInterval_jumpDelta
#print axioms currentAt_crossing_iff
end
end ASEP1D
