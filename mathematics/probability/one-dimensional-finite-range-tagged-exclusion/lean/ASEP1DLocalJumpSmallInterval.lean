import ASEP1DRankStepFiniteRecord
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 8000000
theorem locallyRegular_singleJumpEndpoints {β:Type*} (f:NNReal→β) (s j t:NNReal) (hsj:s<j) (hjt:j≤t)
    (hL:∀v:NNReal,0<v→∃b,leftConstantAt f v b)
    (hR:∀v:NNReal,∃r:NNReal,v<r∧∀w:NNReal,v≤w→w<r→f w=f v)
    (hJ:∀v:NNReal,s<v→v≤t→localHasJump f v→v=j)
    {b:β} (hb:leftConstantAt f j b):f s=b∧f t=f j:=by
  obtain ⟨l,hl,hl'⟩:=hb
  obtain ⟨v,hv,hvj⟩:=exists_between (max_lt hsj hl)
  have hsv:s<v:=(le_max_left _ _).trans_lt hv
  have he:f v=b:=hl' v ((le_max_right _ _).trans_lt hv) hvj
  refine ⟨?_,?_⟩
  · rw [←he]
    exact locallyRegular_noJumpConstant f s v hsv.le hL hR
      (fun u hu huv hj=>not_le.mpr hvj ((hJ u hu (huv.trans (hvj.le.trans hjt)) hj) ▸ huv))
  · symm
    exact locallyRegular_noJumpConstant f j t hjt hL hR
      (fun u hu hut hj=>ne_of_gt hu (hJ u (hsj.trans hu) hut hj))
theorem finiteJumpSet_minGap (J:Finset NNReal):
    ∃δ:ℝ,0<δ∧∀x∈J,∀y∈J,x<y→δ≤(y:ℝ)-(x:ℝ):=by
  let V:Finset ℝ:=insert 1 (((J×ˢJ).filter (fun q=>q.1<q.2)).image (fun q=>(q.2:ℝ)-(q.1:ℝ)))
  have hV:V.Nonempty:=⟨1,Finset.mem_insert_self _ _⟩
  refine ⟨V.min' hV,?_,fun x hx y hy hxy=>?_⟩
  · have h:=Finset.min'_mem V hV
    rcases Finset.mem_insert.mp h with he|he
    · rw [he];norm_num
    · obtain ⟨q,hq,heq⟩:=Finset.mem_image.mp he
      rw [←heq]
      exact sub_pos.mpr (NNReal.coe_lt_coe.mpr ((Finset.mem_filter.mp hq).2))
  · apply Finset.min'_le
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(x,y),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,hxy⟩,rfl⟩)
theorem locallyRegular_smallInterval {β:Type*} (f:NNReal→β) (T:NNReal)
    (hL:∀v:NNReal,0<v→∃b,leftConstantAt f v b)
    (hR:∀v:NNReal,∃r:NNReal,v<r∧∀w:NNReal,v≤w→w<r→f w=f v):
    ∃δ:ℝ,0<δ∧∀s t:NNReal,s≤t→t≤T→(t:ℝ)-(s:ℝ)<δ→
      ((∀v:NNReal,s<v→v≤t→¬localHasJump f v)∨
       ∃j:NNReal,s<j∧j≤t∧localHasJump f j∧∀v:NNReal,s<v→v≤t→localHasJump f v→v=j):=by
  have hF:=localJumps_finite f (fun t ht=>by obtain ⟨b,l,hl,hb⟩:=hL t ht;exact ⟨l,hl,b,hb⟩) hR T
  obtain ⟨δ,hδ,hgap⟩:=finiteJumpSet_minGap hF.toFinset
  refine ⟨δ,hδ,fun s t hst ht hs=>?_⟩
  by_cases h:∃v:NNReal,s<v∧v≤t∧localHasJump f v
  · right
    obtain ⟨j,hj,hjt,hJ⟩:=h
    refine ⟨j,hj,hjt,hJ,fun v hv hvt hJv=>?_⟩
    have hmj:=Set.Finite.mem_toFinset hF |>.mpr (show j∈{t:NNReal|t≤T∧localHasJump f t} from ⟨hjt.trans ht,hJ⟩)
    have hmv:=Set.Finite.mem_toFinset hF |>.mpr (show v∈{t:NNReal|t≤T∧localHasJump f t} from ⟨hvt.trans ht,hJv⟩)
    by_contra he
    rcases lt_or_gt_of_ne he with he|he
    · have hh:=hgap v hmv j hmj he
      have hj':(j:ℝ)≤(t:ℝ):=NNReal.coe_le_coe.mpr hjt
      have hv':(s:ℝ)≤(v:ℝ):=NNReal.coe_le_coe.mpr hv.le
      linarith
    · have hh:=hgap j hmj v hmv he
      have hv':(v:ℝ)≤(t:ℝ):=NNReal.coe_le_coe.mpr hvt
      have hj':(s:ℝ)≤(j:ℝ):=NNReal.coe_le_coe.mpr hj.le
      linarith
  · left
    exact fun v hv hvt hJ=>h ⟨v,hv,hvt,hJ⟩
#print axioms locallyRegular_singleJumpEndpoints
#print axioms finiteJumpSet_minGap
#print axioms locallyRegular_smallInterval
end
end ASEP1D
