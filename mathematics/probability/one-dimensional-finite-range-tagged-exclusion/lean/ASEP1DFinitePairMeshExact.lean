import ASEP1DRelativeBulkRecord
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 7000000
theorem finiteJumpSet_smallPair {β:Type*} (f:NNReal→β) (T s t:NNReal) (hs:s≤t) (ht:t≤T) (J:Finset NNReal)
    (hL:∀t:NNReal,0<t→∃b,leftConstantAt f t b) (hR:∀t:NNReal,∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→f v=f t)
    (hJ:∀t:NNReal,t≤T→localHasJump f t→t∈J)
    (huniq:∀i∈J,∀j∈J,s < i → i ≤ t → s < j → j ≤ t → i=j)
    (ψ:β→β→ℝ) (hψ:∀x,ψ x x=0):
    ψ (f s) (f t)=∑j∈J,if s < j ∧ j ≤ t then ψ (localLeftValue f j) (f j) else 0:=by
  by_cases he:∃j∈J,s < j ∧ j ≤ t
  · obtain ⟨j,hj,hjt⟩:=he
    have hleft:=localLeftValue_constant f j (hL j (pos_of_gt hjt.1))
    have hh:=locallyRegular_singleJumpEndpoints f s j t hjt.1 hjt.2 hL hR
      (fun v hv hvt hvJ=>huniq v (hJ v (hvt.trans ht) hvJ) j hj hv hvt hjt.1 hjt.2) hleft
    rw [hh.1,hh.2,Finset.sum_eq_single j]
    · simp [hjt]
    · intro i hi hij
      have hn:¬(s < i ∧ i ≤ t):=fun h=>hij (huniq i hi j hj h.1 h.2 hjt.1 hjt.2)
      simp [hn]
    · exact fun h=>False.elim (h hj)
  · have H:∀j∈J,¬(s < j ∧ j ≤ t):=fun j hj h=>he ⟨j,hj,h⟩
    have hs' := locallyRegular_noJumpConstant f s t hs hL hR
      (fun v hv hvt hvJ=>he ⟨v,hJ v (hvt.trans ht) hvJ,hv,hvt⟩)
    rw [hs',hψ,Finset.sum_eq_zero (fun j hj=>if_neg (H j hj))]
theorem finiteJumpSet_mesh_pair {β:Type*} (f:NNReal→β) (T:NNReal) (τ:ℕ→NNReal) (hτ:Monotone τ) (n:ℕ) (ht:τ n≤T)
    (J:Finset NNReal) (hL:∀t:NNReal,0<t→∃b,leftConstantAt f t b)
    (hR:∀t:NNReal,∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→f v=f t)
    (hJ:∀t:NNReal,t≤T→localHasJump f t→t∈J)
    (huniq:∀k<n,∀i∈J,∀j∈J,τ k < i → i ≤ τ (k+1) → τ k < j → j ≤ τ (k+1) → i=j)
    (ψ:β→β→ℝ) (hψ:∀x,ψ x x=0):
    (∑i∈Finset.range n,ψ (f (τ i)) (f (τ (i+1))))=∑j∈J,if τ 0<j∧j≤τ n then ψ (localLeftValue f j) (f j) else 0:=by
  calc
    _=∑i∈Finset.range n,∑j∈J,if τ i<j∧j≤τ (i+1) then ψ (localLeftValue f j) (f j) else 0:=by
      apply Finset.sum_congr rfl;intro i hi
      exact finiteJumpSet_smallPair f T (τ i) (τ (i+1)) (hτ (Nat.le_succ i)) ((hτ (Nat.succ_le_of_lt (Finset.mem_range.mp hi))).trans ht) J hL hR hJ
        (huniq i (Finset.mem_range.mp hi)) ψ hψ
    _=_:=finiteJumpWeightPartition J (fun j=>ψ (localLeftValue f j) (f j)) τ hτ n
theorem finiteJumpSet_mesh_pair_eventually {β:Type*} (f:NNReal→β) (s t:NNReal) (hst:s≤t) (J:Finset NNReal)
    (hL:∀t:NNReal,0<t→∃b,leftConstantAt f t b)
    (hR:∀t:NNReal,∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→f v=f t)
    (hJ:∀v:NNReal,v≤t→localHasJump f v→v∈J) (ψ:β→β→ℝ) (hψ:∀x,ψ x x=0):
    ∀ᶠn:ℕ in atTop,
    (∑i∈Finset.range (n+1),ψ (f (rankMeshTime s (rankMeshWidth s t n) i)) (f (rankMeshTime s (rankMeshWidth s t n) (i+1))))=
      ∑j∈J,if s < j ∧ j ≤ t then ψ (localLeftValue f j) (f j) else 0:=by
  obtain ⟨δ,hδ,hgap⟩:=finiteJumpSet_minGap J
  filter_upwards [rankMeshWidth_small s t hst δ hδ] with n hn
  let τ:=rankMeshTime s (rankMeshWidth s t n)
  have hτ:Monotone τ:=by intro i j hij;unfold τ rankMeshTime;gcongr
  have he:τ (n+1)=t:=rankMeshTime_end s t hst n
  have h0:τ 0=s:=by simp [τ,rankMeshTime]
  change (∑i∈Finset.range (n+1),ψ (f (τ i)) (f (τ (i+1))))=_
  rw [←h0,←he]
  apply finiteJumpSet_mesh_pair f t τ hτ (n+1) he.le J hL hR hJ _ ψ hψ
  intro k hk i hi j hj hki hit hkj hjt
  have hwidth:(τ (k+1):ℝ)-(τ k:ℝ)<δ:=by unfold τ;rw [rankMeshTime_succ,NNReal.coe_add,add_sub_cancel_left];exact hn
  by_contra he'
  rcases lt_or_gt_of_ne he' with h|h
  · have H:=hgap i hi j hj h
    have H1:(τ k:ℝ)≤(i:ℝ):=NNReal.coe_le_coe.mpr hki.le
    have H2:(j:ℝ)≤(τ (k+1):ℝ):=NNReal.coe_le_coe.mpr hjt
    linarith
  · have H:=hgap j hj i hi h
    have H1:(τ k:ℝ)≤(j:ℝ):=NNReal.coe_le_coe.mpr hkj.le
    have H2:(i:ℝ)≤(τ (k+1):ℝ):=NNReal.coe_le_coe.mpr hit
    linarith
#print axioms finiteJumpSet_smallPair
#print axioms finiteJumpSet_mesh_pair
#print axioms finiteJumpSet_mesh_pair_eventually
end
end ASEP1D
