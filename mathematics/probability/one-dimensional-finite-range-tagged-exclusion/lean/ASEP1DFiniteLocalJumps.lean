import ASEP1DActualLabAllJumps
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
def localHasJump {β:Type*} (f:NNReal→β) (s:NNReal):Prop:=
  ∃l:NNReal,l<s∧∃b:β,(∀v:NNReal,l<v→v<s→f v=b)∧f s≠b
theorem locallyConstant_noJump {β:Type*} (f:NNReal→β) (l s r:NNReal) (b:β)
    (hls:l<s) (hsr:s<r) (h:∀v:NNReal,l<v→v<r→f v=b):¬localHasJump f s:=by
  rintro ⟨l',hl',b',hb,hne⟩
  obtain ⟨v,hv,hvs⟩:=exists_between (max_lt hls hl')
  have he:=h v ((le_max_left _ _).trans_lt hv) (hvs.trans hsr)
  have he':=hb v ((le_max_right _ _).trans_lt hv) hvs
  exact hne ((h s hls hsr).trans (he.symm.trans he'))
theorem localJump_isolated {β:Type*} (f:NNReal→β)
    (hL:∀t:NNReal,0<t→∃l:NNReal,l<t∧∃b:β,∀v:NNReal,l<v→v<t→f v=b)
    (hR:∀t:NNReal,∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→f v=f t):
    ∀t:NNReal,∃U:Set NNReal,IsOpen U∧t∈U∧∀s∈U,localHasJump f s→s=t:=by
  intro t
  obtain ⟨r,hr,hR'⟩:=hR t
  by_cases ht:0<t
  · obtain ⟨l,hl,b,hL'⟩:=hL t ht
    refine ⟨Set.Ioo l r,isOpen_Ioo,⟨hl,hr⟩,?_⟩
    intro s hs hJ
    by_contra hst
    rcases lt_or_gt_of_ne hst with h|h
    · exact locallyConstant_noJump f l s t b hs.1 h hL' hJ
    · exact locallyConstant_noJump f t s r (f t) h hs.2 (fun v hv hvr=>hR' v hv.le hvr) hJ
  · have ht0:t=0:=le_antisymm (le_of_not_gt ht) bot_le
    subst t
    refine ⟨Set.Iio r,isOpen_Iio,hr,?_⟩
    intro s hs hJ
    by_contra h
    exact locallyConstant_noJump f 0 s r (f 0) (pos_iff_ne_zero.mpr h) hs (fun v hv hvr=>hR' v hv.le hvr) hJ
theorem localJumps_finite {β:Type*} (f:NNReal→β)
    (hL:∀t:NNReal,0<t→∃l:NNReal,l<t∧∃b:β,∀v:NNReal,l<v→v<t→f v=b)
    (hR:∀t:NNReal,∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→f v=f t) (T:NNReal):
    {t:NNReal|t≤T∧localHasJump f t}.Finite:=by
  choose U hU using localJump_isolated f hL hR
  obtain ⟨V,hV⟩:∃V:Finset NNReal,Set.Icc (0:NNReal) T⊆⋃i∈V,U i:=isCompact_Icc.elim_finite_subcover U (fun t=>(hU t).1)
    (fun t ht=>Set.mem_iUnion.mpr ⟨t,(hU t).2.1⟩)
  apply V.finite_toSet.subset
  intro t ht
  obtain ⟨s,hs⟩:=Set.mem_iUnion.mp (hV (show t∈Set.Icc (0:NNReal) T from ⟨bot_le,ht.1⟩))
  obtain ⟨hsV,htU⟩:=Set.mem_iUnion.mp hs
  have he: t=s:=(hU s).2.2 t htU ht.2
  simpa [he] using hsV
#print axioms locallyConstant_noJump
#print axioms localJump_isolated
#print axioms localJumps_finite
end
end ASEP1D
