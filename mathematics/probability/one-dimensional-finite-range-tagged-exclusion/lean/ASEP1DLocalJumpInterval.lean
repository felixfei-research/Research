import ASEP1DRankRightConstant
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem finiteJumpSumInt_interval (f:NNReal→ℤ) (s T:NNReal) (hst:s≤T) (J:Finset NNReal)
    (hL:∀t:NNReal,0<t→∃b,leftConstantAt f t b)
    (hR:∀t:NNReal,∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→f v=f t)
    (hJ:∀t:NNReal,s<t→t≤T→localHasJump f t→t∈J)
    (hs:∀t∈J,s<t) (hT:∀t∈J,t≤T):
    f T-f s=∑t∈J,jumpDeltaInt f t:=by
  have hf:({t:NNReal|t≤s∧localHasJump f t}).Finite:=localJumps_finite f (fun t ht=>by obtain ⟨b,l,hl,hb⟩:=hL t ht;exact ⟨l,hl,b,hb⟩) hR s
  let I:=hf.toFinset
  have hi:∀t∈I,0<t:=by
    intro t ht
    obtain ⟨l,hl,b,hb⟩:=((Set.Finite.mem_toFinset hf).mp ht).2
    exact (zero_le l).trans_lt hl
  have hiS:∀t∈I,t≤s:=fun t ht=>((Set.Finite.mem_toFinset hf).mp ht).1
  have hiJ:Disjoint I J:=Finset.disjoint_left.mpr fun t ht hj=>not_le.mpr (hs t hj) (hiS t ht)
  have Hs:=finiteJumpSumInt f s I hL hR (fun t ht hj=>(Set.Finite.mem_toFinset hf).mpr ⟨ht,hj⟩) hi hiS
  have HT:=finiteJumpSumInt f T (I∪J) hL hR
    (fun t ht hj=>by
      by_cases he:t≤s
      · exact Finset.mem_union_left J ((Set.Finite.mem_toFinset hf).mpr ⟨he,hj⟩)
      · exact Finset.mem_union_right I (hJ t (lt_of_not_ge he) ht hj))
    (fun t ht=>by rcases Finset.mem_union.mp ht with ht|ht;exact hi t ht;exact (zero_le s).trans_lt (hs t ht))
    (fun t ht=>by rcases Finset.mem_union.mp ht with ht|ht;exact (hiS t ht).trans hst;exact hT t ht)
  rw [Finset.sum_union hiJ] at HT
  omega
theorem locallyRegular_noJumpConstant {β:Type*} (f:NNReal→β) (s t:NNReal) (hst:s≤t)
    (hL:∀v:NNReal,0<v→∃b,leftConstantAt f v b)
    (hR:∀v:NNReal,∃r:NNReal,v<r∧∀w:NNReal,v≤w→w<r→f w=f v)
    (hJ:∀v:NNReal,s<v→v≤t→¬localHasJump f v):f s=f t:=by
  let g:NNReal→ℤ:=fun v=>if f v=f s then 1 else 0
  have hLg:∀v:NNReal,0<v→∃b,leftConstantAt g v b:=by
    intro v hv
    obtain ⟨b,l,hl,hb⟩:=hL v hv
    refine ⟨if b=f s then 1 else 0,l,hl,fun w hw hwv=>?_⟩
    simp [g,hb w hw hwv]
  have hRg:∀v:NNReal,∃r:NNReal,v<r∧∀w:NNReal,v≤w→w<r→g w=g v:=by
    intro v
    obtain ⟨r,hr,h⟩:=hR v
    exact ⟨r,hr,fun w hw hwr=>by simp [g,h w hw hwr]⟩
  have hjg:∀v:NNReal,s<v→v≤t→localHasJump g v→v∈(∅:Finset NNReal):=by
    intro v hv hvt hj
    obtain ⟨b,hb⟩:=hL v ((zero_le s).trans_lt hv)
    have he:f v=b:=by
      by_contra hne
      exact hJ v hv hvt (by obtain ⟨l,hl,h⟩:=hb;exact ⟨l,hl,b,h,hne⟩)
    obtain ⟨l,hl,h⟩:=hb
    obtain ⟨u,hu,c,hc,hn⟩:=hj
    obtain ⟨w,hw,hwv⟩:=exists_between (max_lt hl hu)
    have h1:=h w ((le_max_left _ _).trans_lt hw) hwv
    have h2:=hc w ((le_max_right _ _).trans_lt hw) hwv
    have heq:g v=c:=by simpa [g,he,h1] using h2
    exact False.elim (hn heq)
  have H:=finiteJumpSumInt_interval g s t hst ∅ hLg hRg hjg (by simp) (by simp)
  simp [g] at H
  by_contra hn
  simp [Ne.symm hn] at H
#print axioms finiteJumpSumInt_interval
#print axioms locallyRegular_noJumpConstant
end
end ASEP1D
