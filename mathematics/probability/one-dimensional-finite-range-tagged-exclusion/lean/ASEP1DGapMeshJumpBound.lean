import ASEP1DAmbientMeshStopErrorExpectation
import ASEP1DActualAmbientGapJumpBound
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1200000
theorem locallyRegular_gridJumpBound_eventually (f:NNReal→ℕ) (b:NNReal→ℕ) (T:NNReal) (K:ℤ) (hK:0≤K)
    (hL:∀v:NNReal,0<v→leftConstantAt f v (b v))
    (hR:∀v:NNReal,∃r:NNReal,v<r∧∀w:NNReal,v≤w→w<r→f w=f v)
    (hB:∀v:NNReal,0<v→|(f v:ℤ)-(b v:ℤ)|≤K):
    ∀ᶠn:ℕ in atTop,∀i<n+1,
      |(f (rankMeshTime 0 (rankMeshWidth 0 T n) (i+1)):ℤ)-(f (rankMeshTime 0 (rankMeshWidth 0 T n) i):ℤ)|≤K:=by
  have hL':∀v:NNReal,0<v→∃x,leftConstantAt f v x:=fun v hv=>⟨_,hL v hv⟩
  obtain ⟨δ,hδ,hsmall⟩:=locallyRegular_smallInterval f T hL' hR
  filter_upwards [rankMeshWidth_small 0 T (zero_le _) δ hδ] with n hn
  intro i hi
  let s:=rankMeshTime 0 (rankMeshWidth 0 T n) i
  let t:=rankMeshTime 0 (rankMeshWidth 0 T n) (i+1)
  have hst:s≤t:=by unfold s t;rw [rankMeshTime_succ];exact le_add_of_nonneg_right (zero_le _)
  have ht:t≤T:=by rw [←rankMeshTime_end 0 T (zero_le _) n];unfold t rankMeshTime;gcongr;omega
  have hs:(t:ℝ)-(s:ℝ)<δ:=by unfold t s;rw [rankMeshTime_succ,NNReal.coe_add,add_sub_cancel_left];exact hn
  change |(f t:ℤ)-(f s:ℤ)|≤K
  rcases hsmall s t hst ht hs with h|⟨j,hj,hjt,hJ,huniq⟩
  · rw [locallyRegular_noJumpConstant f s t hst hL' hR h,sub_self,abs_zero]
    exact hK
  · have H:=locallyRegular_singleJumpEndpoints f s j t hj hjt hL' hR huniq (hL j ((zero_le s).trans_lt hj))
    rw [H.1,H.2]
    exact hB j ((zero_le s).trans_lt hj)
theorem actualGap_meshJumpBound_eventuallyAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (T:NNReal):
    ∀ᵐω∂pathLaw S ρ hρ hρ1 p hp,∀ᶠn:ℕ in atTop,∀i<n+1,
      |(actualAmbientGapAdapted S (rankMeshTime 0 (rankMeshWidth 0 T n) (i+1)) ω 0:ℤ)-
       (actualAmbientGapAdapted S (rankMeshTime 0 (rankMeshWidth 0 T n) i) ω 0:ℤ)|≤2*L:=by
  filter_upwards [actualAmbientGap_locallyRegAE S hS ρ hρ hρ1 p hp,actualAmbientGapAdapted_exactAllAE S hS ρ hρ hρ1 p hp,actualAmbientGap_jumpBoundAE S hS ρ hρ hρ1 p hp L hL hZ] with ω hr he hb
  have H:=locallyRegular_gridJumpBound_eventually (fun t=>actualAmbientGap S ω t 0) (fun t=>ambientGapBefore S ω t 0) T (2*L) (by omega) (hr 0).1 (hr 0).2 (fun t ht=>hb t ht 0)
  simpa only [he] using H
#print axioms locallyRegular_gridJumpBound_eventually
#print axioms actualGap_meshJumpBound_eventuallyAE
end
end ASEP1D
