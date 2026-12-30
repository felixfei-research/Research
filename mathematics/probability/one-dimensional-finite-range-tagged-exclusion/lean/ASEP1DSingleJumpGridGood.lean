import ASEP1DAmbientGridStop
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 8000000
theorem locallyRegular_smallInterval_values {β:Type*} (f:NNReal→β) (s t:NNReal) (hst:s≤t)
    (hL:∀v:NNReal,0<v→∃b,leftConstantAt f v b)
    (hR:∀v:NNReal,∃r:NNReal,v<r∧∀w:NNReal,v≤w→w<r→f w=f v)
    (hJ:(∀v:NNReal,s<v→v≤t→¬localHasJump f v)∨
       ∃j:NNReal,s<j∧j≤t∧localHasJump f j∧∀v:NNReal,s<v→v≤t→localHasJump f v→v=j)
    (v:NNReal) (hv:s≤v) (hvt:v≤t):f v=f s∨f v=f t:=by
  rcases hJ with h|⟨j,hj,hjt,hJ,huniq⟩
  · left
    exact (locallyRegular_noJumpConstant f s v hv hL hR fun w hw hwv=>h w hw (hwv.trans hvt)).symm
  · by_cases H:v<j
    · left
      exact (locallyRegular_noJumpConstant f s v hv hL hR fun w hw hwv HJ=>not_le.mpr H ((huniq w hw (hwv.trans hvt) HJ) ▸ hwv)).symm
    · right
      exact locallyRegular_noJumpConstant f v t hvt hL hR (fun w hw hwt HJ=>not_le.mpr hw ((huniq w (hj.trans_le ((not_lt.mp H).trans hw.le)) hwt HJ) ▸ not_lt.mp H))
theorem locallyRegular_gridGood_eventually {β:Type*} (f:NNReal→β) (T:NNReal)
    (hL:∀v:NNReal,0<v→∃b,leftConstantAt f v b)
    (hR:∀v:NNReal,∃r:NNReal,v<r∧∀w:NNReal,v≤w→w<r→f w=f v)
    (P:β→Prop):
    ∀ᶠn:ℕ in atTop,∀i<n+1, P (f (rankMeshTime 0 (rankMeshWidth 0 T n) i))→
      P (f (rankMeshTime 0 (rankMeshWidth 0 T n) (i+1)))→
      ∀v:NNReal,rankMeshTime 0 (rankMeshWidth 0 T n) i≤v→v≤rankMeshTime 0 (rankMeshWidth 0 T n) (i+1)→P (f v):=by
  obtain ⟨δ,hδ,hsmall⟩:=locallyRegular_smallInterval f T hL hR
  filter_upwards [rankMeshWidth_small 0 T (zero_le _) δ hδ] with n hn
  intro i hi ha hb v hv hvt
  let s:=rankMeshTime 0 (rankMeshWidth 0 T n) i
  let t:=rankMeshTime 0 (rankMeshWidth 0 T n) (i+1)
  have hst:s≤t:=by unfold s t;rw [rankMeshTime_succ];exact le_add_of_nonneg_right (zero_le _)
  have ht:t≤T:=by rw [←rankMeshTime_end 0 T (zero_le _) n];unfold t rankMeshTime;gcongr;omega
  have hs:(t:ℝ)-(s:ℝ)<δ:=by unfold t s;rw [rankMeshTime_succ,NNReal.coe_add,add_sub_cancel_left];exact hn
  rcases locallyRegular_smallInterval_values f s t hst hL hR (hsmall s t hst ht hs) v hv hvt with H|H
  · exact H ▸ ha
  · exact H ▸ hb
#print axioms locallyRegular_smallInterval_values
#print axioms locallyRegular_gridGood_eventually
end
end ASEP1D
