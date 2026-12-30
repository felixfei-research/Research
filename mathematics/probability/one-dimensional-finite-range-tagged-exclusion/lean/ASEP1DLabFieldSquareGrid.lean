import ASEP1DLabFieldMartingaleL2
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2000000
theorem labFieldTotal_gridAbsBound (S D:Finset ℤ) (q:ℤ→ℤ→ℝ) (C:ℝ) (hC:0≤C) (hBq:∀u z,|q u z|≤C)
    (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (hf:∀t:NNReal,(labFieldJumpTimes S D a t).Finite)
    (τ:ℕ→NNReal) (hτ:Monotone τ) (n:ℕ):
    (∑i∈Finset.range n,|labFieldJumpTotal S D q a (τ i) (τ (i+1))|)≤C*labFieldCount S D a (τ n):=by
  let J:=(hf (τ n)).toFinset
  have H(i:ℕ)(hi:i∈Finset.range n):|labFieldJumpTotal S D q a (τ i) (τ (i+1))|≤∑v∈J,if τ i<v∧v≤τ (i+1) then C else 0:=by
    rw [labFieldTotal_intervalSum S D q a _ _ _ (hτ (Nat.succ_le_of_lt (Finset.mem_range.mp hi))) (hf _) (hf _)]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro v hv
    split_ifs
    · exact labFieldAt_bound S q C hC hBq a v
    · simp
  calc
    _≤∑i∈Finset.range n,∑v∈J,if τ i<v∧v≤τ (i+1) then C else 0:=Finset.sum_le_sum H
    _=∑v∈J,if τ 0<v∧v≤τ n then C else 0:=finiteJumpWeightPartition J (fun _=>C) τ hτ n
    _≤∑v∈J,C:=by apply Finset.sum_le_sum;intro v hv;split_ifs <;> simp_all
    _=_:=by rw [labFieldCount_eqCard S D a (τ n) (hf _)];simp [J,nsmul_eq_mul];ring
theorem labFieldTotal_gridSquare_eventually (S D:Finset ℤ) (q:ℤ→ℤ→ℝ)
    (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (hf:∀t:NNReal,(labFieldJumpTimes S D a t).Finite)
    (s t:NNReal) (hst:s≤t):
    ∀ᶠn:ℕ in atTop,(∑i∈Finset.range (n+1),(labFieldJumpTotal S D q a (rankMeshTime s (rankMeshWidth s t n) i) (rankMeshTime s (rankMeshWidth s t n) (i+1)))^2)=
      labFieldJumpTotal S D (fun u z=>(q u z)^2) a s t:=by
  let J:=(hf t).toFinset
  obtain ⟨δ,hδ,hgap⟩:=finiteJumpSet_minGap J
  filter_upwards [rankMeshWidth_small s t hst δ hδ] with n hn
  let τ:=rankMeshTime s (rankMeshWidth s t n)
  have hτ:Monotone τ:=by intro i j hij;unfold τ rankMeshTime;gcongr
  have hT:τ (n+1)=t:=rankMeshTime_end s t hst n
  have h0:τ 0=s:=by simp [τ,rankMeshTime]
  have huniq:∀i<n+1,∀u∈J,∀v∈J,τ i<u→u≤τ (i+1)→τ i<v→v≤τ (i+1)→u=v:=by
    intro i hi u hu v hv hiu hui hiv hvi
    have hwidth:(τ (i+1):ℝ)-(τ i:ℝ)<δ:=by unfold τ;rw [rankMeshTime_succ,NNReal.coe_add,add_sub_cancel_left];exact hn
    by_contra he
    rcases lt_or_gt_of_ne he with h|h
    · have H:=hgap u hu v hv h
      have h1:(τ i:ℝ)≤(u:ℝ):=NNReal.coe_le_coe.mpr hiu.le
      have h2:(v:ℝ)≤(τ (i+1):ℝ):=NNReal.coe_le_coe.mpr hvi
      linarith
    · have H:=hgap v hv u hu h
      have h1:(τ i:ℝ)≤(v:ℝ):=NNReal.coe_le_coe.mpr hiv.le
      have h2:(u:ℝ)≤(τ (i+1):ℝ):=NNReal.coe_le_coe.mpr hui
      linarith
  have H(i:ℕ)(hi:i∈Finset.range (n+1)):
      (labFieldJumpTotal S D q a (τ i) (τ (i+1)))^2=∑v∈J,if τ i<v∧v≤τ (i+1) then labFieldAt S (fun u z=>(q u z)^2) a v else 0:=by
    rw [labFieldTotal_intervalSum S D q a _ _ _ ((hτ (Nat.succ_le_of_lt (Finset.mem_range.mp hi))).trans (le_of_eq hT)) (hf _) (hf _)]
    by_cases he:∃v∈J,τ i<v∧v≤τ (i+1)
    · obtain ⟨v,hv,hvt⟩:=he
      rw [Finset.sum_eq_single v,Finset.sum_eq_single v]
      · rw [if_pos hvt,if_pos hvt,labFieldAt_sq]
      · intro u hu hne
        have hn:¬(τ i<u∧u≤τ (i+1)):=fun h=>hne (huniq i (Finset.mem_range.mp hi) u hu v hv h.1 h.2 hvt.1 hvt.2)
        rw [if_neg hn]
      · exact fun h=>False.elim (h hv)
      · intro u hu hne
        have hn:¬(τ i<u∧u≤τ (i+1)):=fun h=>hne (huniq i (Finset.mem_range.mp hi) u hu v hv h.1 h.2 hvt.1 hvt.2)
        rw [if_neg hn]
      · exact fun h=>False.elim (h hv)
    · have H:∀v∈J,¬(τ i<v∧v≤τ (i+1)):=fun v hv h=>he ⟨v,hv,h⟩
      rw [Finset.sum_eq_zero (fun v hv=>if_neg (H v hv)),Finset.sum_eq_zero (fun v hv=>if_neg (H v hv)),zero_pow (by norm_num)]
  change (∑i∈Finset.range (n+1),(labFieldJumpTotal S D q a (τ i) (τ (i+1)))^2)=_
  rw [Finset.sum_congr rfl H,finiteJumpWeightPartition J (fun v=>labFieldAt S (fun u z=>(q u z)^2) a v) τ hτ (n+1),h0,hT]
  unfold labFieldJumpTotal
  rw [dif_pos (hf t)]
#print axioms labFieldTotal_gridAbsBound
#print axioms labFieldTotal_gridSquare_eventually
end
end ASEP1D
