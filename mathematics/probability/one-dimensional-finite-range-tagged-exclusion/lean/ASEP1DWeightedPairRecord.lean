import ASEP1DActualRelativeBulkPhysicalScore
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem localPairRegular {β γ:Type*} (f:NNReal→β) (g:NNReal→γ)
    (hF1:∀t:NNReal,0<t→∃b,leftConstantAt f t b)
    (hF2:∀t:NNReal,∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→f v=f t)
    (hG1:∀t:NNReal,0<t→∃b,leftConstantAt g t b)
    (hG2:∀t:NNReal,∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→g v=g t):
    (∀t:NNReal,0<t→∃b,leftConstantAt (fun v=>(f v,g v)) t b)∧
    (∀t:NNReal,∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→(f v,g v)=(f t,g t)):=by
  constructor
  · intro t ht
    obtain ⟨b,l,hl,hb⟩:=hF1 t ht
    obtain ⟨c,r,hr,hc⟩:=hG1 t ht
    refine ⟨(b,c),max l r,max_lt hl hr,fun v hv hvt=>?_⟩
    exact Prod.ext (hb v ((le_max_left _ _).trans_lt hv) hvt) (hc v ((le_max_right _ _).trans_lt hv) hvt)
  · intro t
    obtain ⟨l,hl,hb⟩:=hF2 t
    obtain ⟨r,hr,hc⟩:=hG2 t
    refine ⟨min l r,lt_min hl hr,fun v hv hvt=>?_⟩
    exact Prod.ext (hb v hv (hvt.trans_le (min_le_left _ _))) (hc v hv (hvt.trans_le (min_le_right _ _)))
theorem localLeftValue_pair {β γ:Type*} (f:NNReal→β) (g:NNReal→γ) (t:NNReal)
    (hF:∃b,leftConstantAt f t b) (hG:∃b,leftConstantAt g t b):
    localLeftValue (fun v=>(f v,g v)) t=(localLeftValue f t,localLeftValue g t):=by
  obtain ⟨l,hl,hb⟩:=localLeftValue_constant f t hF
  obtain ⟨r,hr,hc⟩:=localLeftValue_constant g t hG
  apply localLeftValue_eq
  refine ⟨max l r,max_lt hl hr,fun v hv hvt=>?_⟩
  exact Prod.ext (hb v ((le_max_left _ _).trans_lt hv) hvt) (hc v ((le_max_right _ _).trans_lt hv) hvt)
theorem localHasJump_pair {β γ:Type*} (f:NNReal→β) (g:NNReal→γ) (t:NNReal)
    (hF:∃b,leftConstantAt f t b) (hG:∃b,leftConstantAt g t b):
    localHasJump (fun v=>(f v,g v)) t↔localHasJump f t∨localHasJump g t:=by
  have hFG:∃b,leftConstantAt (fun v=>(f v,g v)) t b:=by
    obtain ⟨l,hl,hb⟩:=localLeftValue_constant f t hF
    obtain ⟨r,hr,hc⟩:=localLeftValue_constant g t hG
    exact ⟨(localLeftValue f t,localLeftValue g t),max l r,max_lt hl hr,fun v hv hvt=>Prod.ext (hb v ((le_max_left _ _).trans_lt hv) hvt) (hc v ((le_max_right _ _).trans_lt hv) hvt)⟩
  rw [localHasJump_iff_leftValue _ _ hFG,localHasJump_iff_leftValue _ _ hF,localHasJump_iff_leftValue _ _ hG,localLeftValue_pair f g t hF hG]
  constructor
  · intro h
    by_cases hF':f t=localLeftValue f t
    · right;intro hG';exact h (Prod.ext hF' hG')
    · exact Or.inl hF'
  · intro h he
    exact h.elim (fun H=>H (congrArg Prod.fst he)) (fun H=>H (congrArg Prod.snd he))
#print axioms localPairRegular
#print axioms localLeftValue_pair
#print axioms localHasJump_pair
end
end ASEP1D
