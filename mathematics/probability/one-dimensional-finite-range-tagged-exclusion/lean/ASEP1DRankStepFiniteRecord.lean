import ASEP1DRankStepTwoSidedSupport
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem finiteFamily_left {α β:Type*} (F:Finset α) (f:NNReal→α→β) (L:α→β) (t:NNReal) (ht:0<t)
    (h:∀x∈F,∃l:NNReal,l<t∧∀v:NNReal,l<v→v<t→f v x=L x):
    ∃l:NNReal,l<t∧∀v:NNReal,l<v→v<t→∀x∈F,f v x=L x:=by
  induction F using Finset.induction_on with
  | empty=>exact ⟨0,ht,fun _ _ _ _ hx=>False.elim (Finset.notMem_empty _ hx)⟩
  | @insert x V hx ih=>
    obtain ⟨l,hl,hV⟩:=ih (fun y hy=>h y (Finset.mem_insert_of_mem hy))
    obtain ⟨r,hr,hx'⟩:=h x (Finset.mem_insert_self _ _)
    refine ⟨max l r,max_lt hl hr,fun v hv hvt y hy=>?_⟩
    rcases Finset.mem_insert.mp hy with rfl|hy
    · exact hx' v ((le_max_right _ _).trans_lt hv) hvt
    · exact hV v ((le_max_left _ _).trans_lt hv) hvt y hy
theorem finiteFamily_right {α β:Type*} (F:Finset α) (f:NNReal→α→β) (t:NNReal)
    (h:∀x∈F,∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→f v x=f t x):
    ∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→∀x∈F,f v x=f t x:=by
  induction F using Finset.induction_on with
  | empty=>exact ⟨t+1,by simp,fun _ _ _ _ hx=>False.elim (Finset.notMem_empty _ hx)⟩
  | @insert x V hx ih=>
    obtain ⟨l,hl,hV⟩:=ih (fun y hy=>h y (Finset.mem_insert_of_mem hy))
    obtain ⟨r,hr,hx'⟩:=h x (Finset.mem_insert_self _ _)
    refine ⟨min l r,lt_min hl hr,fun v hv hvr y hy=>?_⟩
    rcases Finset.mem_insert.mp hy with rfl|hy
    · exact hx' v hv (hvr.trans_le (min_le_right _ _))
    · exact hV v hv (hvr.trans_le (min_le_left _ _)) y hy
def rankStepProjection (S:Finset ℤ) (u:ASEPFiniteRangeMarkedState (embeddedSupport S)):({x:Site//x∈rankStepAllSupport S}→Bool)×ASEPFiniteRangeCountRegister (embeddedSupport S):=
  (fun x=>u.1 x,u.2)
def actualRankStepRecord (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal):=
  (rankStepProjection S (asepFiniteRangeMarkedJointRegularization (embeddedSupport S) a t),actualOrderRank S a t)
theorem rankStepProjection_test_eq (S:Finset ℤ) (u u' v v':ASEPFiniteRangeMarkedState (embeddedSupport S))
    (hu:rankStepProjection S u=rankStepProjection S u') (hv:rankStepProjection S v=rankStepProjection S v'):
    rankStepTest S u v=rankStepTest S u' v':=by
  exact rankStepTest_both_support S u u' v v'
    (fun x hx=>congrFun (congrArg Prod.fst hu) ⟨x,hx⟩)
    (fun x hx=>congrFun (congrArg Prod.fst hv) ⟨x,hx⟩)
    (show (rankStepProjection S u).2=(rankStepProjection S u').2 from congrArg Prod.snd hu) (show (rankStepProjection S v).2=(rankStepProjection S v').2 from congrArg Prod.snd hv)
theorem actualRankStepRecord_left (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal) (ht:0<t)
    (c:ASEPFiniteRangeCountRegister (embeddedSupport S)) (L:ActualPalmConfig)
    (hc:∃l:NNReal,l<t∧∀v:NNReal,l<v→v<t→asepFiniteRangeMarkedCountRegularization (embeddedSupport S) a v=c)
    (hL:∀x:Site,∃l:NNReal,l<t∧∀v:NNReal,l<v→v<t→asepFiniteRangeMarkedEnvRegularization (embeddedSupport S) a v x=L x)
    (hr:leftConstantAt (actualOrderRank S a) t (rankBefore S a t)):
    leftConstantAt (actualRankStepRecord S a) t (rankStepProjection S (L,c),rankBefore S a t):=by
  obtain ⟨l,hl,hl'⟩:=hc
  obtain ⟨r,hr',hr''⟩:=finiteFamily_left (rankStepAllSupport S) (asepFiniteRangeMarkedEnvRegularization (embeddedSupport S) a) L t ht (fun x _=>hL x)
  obtain ⟨u,hu,hu'⟩:=hr
  refine ⟨max l (max r u),max_lt hl (max_lt hr' hu),fun v hv hvt=>?_⟩
  apply Prod.ext
  · apply Prod.ext
    · funext x
      exact hr'' v (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hv) hvt x x.2
    · exact hl' v ((le_max_left _ _).trans_lt hv) hvt
  · exact hu' v (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hv) hvt
theorem actualRankStepRecord_right (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal)
    (hL:∀x:Site,∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→asepFiniteRangeMarkedEnvRegularization (embeddedSupport S) a v x=
        asepFiniteRangeMarkedEnvRegularization (embeddedSupport S) a t x)
    (hr:∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→actualOrderRank S a v=actualOrderRank S a t):
    ∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→actualRankStepRecord S a v=actualRankStepRecord S a t:=by
  obtain ⟨l,hl,hl'⟩:=asepFiniteRangeMarkedCountRegularizationRightConstant (embeddedSupport S) a t
  obtain ⟨r,hr',hr''⟩:=finiteFamily_right (rankStepAllSupport S) (asepFiniteRangeMarkedEnvRegularization (embeddedSupport S) a) t (fun x _=>hL x)
  obtain ⟨u,hu,hu'⟩:=hr
  refine ⟨min l (min r u),lt_min hl (lt_min hr' hu),fun v hv hvr=>?_⟩
  apply Prod.ext
  · apply Prod.ext
    · funext x
      exact hr'' v hv (hvr.trans_le ((min_le_right _ _).trans (min_le_left _ _))) x x.2
    · exact hl' v hv (hvr.trans_le (min_le_left _ _))
  · exact hu' v hv (hvr.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
#print axioms finiteFamily_left
#print axioms finiteFamily_right
#print axioms rankStepProjection_test_eq
#print axioms actualRankStepRecord_left
#print axioms actualRankStepRecord_right
end
end ASEP1D
