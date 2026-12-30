import ASEP1DLabFieldPieceMaximal
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2000000
def labMovingFieldTotal (S D:Finset ℤ) (q:NNReal→ℤ→ℤ→ℝ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal):ℝ:=
  if h:(labFieldJumpTimes S D a t).Finite then ∑v∈h.toFinset,labFieldAt S (q v) a v else 0
theorem labMovingFieldTotal_extend (S D:Finset ℤ) (q:NNReal→ℤ→ℤ→ℝ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S))
    (t T:NNReal) (ht:t≤T) (hf:(labFieldJumpTimes S D a t).Finite) (hF:(labFieldJumpTimes S D a T).Finite):
    labMovingFieldTotal S D q a t=∑v∈hF.toFinset,if v≤t then labFieldAt S (q v) a v else 0:=by
  unfold labMovingFieldTotal
  rw [dif_pos hf]
  have hsub:hf.toFinset⊆hF.toFinset:=by
    intro v hv
    obtain ⟨h0,hvt,hleg⟩:=(Set.Finite.mem_toFinset hf).mp hv
    exact (Set.Finite.mem_toFinset hF).mpr ⟨h0,hvt.trans ht,hleg⟩
  calc
    _=∑v∈hf.toFinset,if v≤t then labFieldAt S (q v) a v else 0:=Finset.sum_congr rfl fun v hv=>(if_pos ((Set.Finite.mem_toFinset hf).mp hv).2.1).symm
    _=_:=by
      apply Finset.sum_subset hsub
      intro v hv hn
      apply if_neg
      intro h
      obtain ⟨h0,hvT,hleg⟩:=(Set.Finite.mem_toFinset hF).mp hv
      exact hn ((Set.Finite.mem_toFinset hf).mpr ⟨h0,h,hleg⟩)
theorem labTimeClip_interval_iff (s u t v:NNReal) (hsu:s≤u):
    s<v∧v≤labTimeClip s u t↔s<v∧v≤u∧v≤t:=by
  unfold labTimeClip
  constructor
  · rintro ⟨hsv,h⟩
    rcases le_max_iff.mp h with h|h
    · exact False.elim (not_le_of_gt hsv h)
    · exact ⟨hsv,(le_min_iff.mp h).2,(le_min_iff.mp h).1⟩
  · rintro ⟨hsv,hvu,hvt⟩
    exact ⟨hsv,(le_min hvt hvu).trans (le_max_right _ _)⟩
theorem labMovingFieldAt_diff (S:Finset ℤ) (q:NNReal→ℤ→ℤ→ℝ) (K:ℝ) (hK:0≤K)
    (hLip:∀s t u z,|q s u z-q t u z|≤K*|(s:ℝ)-(t:ℝ)|)
    (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (v s t:NNReal):
    |labFieldAt S (q s) a v-labFieldAt S (q t) a v|≤K*|(s:ℝ)-(t:ℝ)|:=by
  unfold labFieldAt
  split_ifs
  · exact hLip _ _ _ _
  · rw [sub_self,abs_zero]
    positivity
theorem labMovingFieldTotal_meshError (S D:Finset ℤ) (q:NNReal→ℤ→ℤ→ℝ) (K:ℝ) (hK:0≤K)
    (hLip:∀s t u z,|q s u z-q t u z|≤K*|(s:ℝ)-(t:ℝ)|)
    (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (hf:∀t:NNReal,(labFieldJumpTimes S D a t).Finite)
    (T t:NNReal) (ht:t≤T) (n:ℕ):
    let d:=rankMeshWidth 0 T n
    let τ:=rankMeshTime 0 d
    |labMovingFieldTotal S D q a t-
      ∑i∈Finset.range (n+1),labFieldJumpTotal S D (q (τ i)) a (τ i) (labTimeClip (τ i) (τ (i+1)) t)|≤K*(d:ℝ)*labFieldCount S D a T:=by
  dsimp only
  let d:=rankMeshWidth 0 T n
  let τ:=rankMeshTime 0 d
  have hτ:Monotone τ:=by intro i j hij;unfold τ rankMeshTime;gcongr
  have hT:τ (n+1)=T:=rankMeshTime_end 0 T (zero_le _) n
  have h0:τ 0=0:=by simp [τ,rankMeshTime]
  let J:=(hf T).toFinset
  have hJ(v:NNReal)(hv:v∈J):0<v∧v≤T:=⟨((Set.Finite.mem_toFinset _).mp hv).1,((Set.Finite.mem_toFinset _).mp hv).2.1⟩
  have H(i:ℕ)(hi:i∈Finset.range (n+1)):labFieldJumpTotal S D (q (τ i)) a (τ i) (labTimeClip (τ i) (τ (i+1)) t)=
      ∑v∈J,if τ i<v∧v≤τ (i+1)∧v≤t then labFieldAt S (q (τ i)) a v else 0:=by
    have hb:labTimeClip (τ i) (τ (i+1)) t≤T:=(labTimeClip_bounds _ _ (hτ (Nat.le_succ _)) _).2.trans ((hτ (Nat.succ_le_of_lt (Finset.mem_range.mp hi))).trans (le_of_eq hT))
    rw [labFieldTotal_intervalSum S D (q (τ i)) a _ _ _ hb (hf _) (hf _)]
    apply Finset.sum_congr rfl
    intro v hv
    have he:=labTimeClip_interval_iff (τ i) (τ (i+1)) t v (hτ (Nat.le_succ _))
    by_cases h:τ i<v∧v≤labTimeClip (τ i) (τ (i+1)) t
    · rw [if_pos h,if_pos (he.mp h)]
    · rw [if_neg h,if_neg (fun h'=>h (he.mpr h'))]
  change |labMovingFieldTotal S D q a t-(∑i∈Finset.range (n+1),labFieldJumpTotal S D (q (τ i)) a (τ i) (labTimeClip (τ i) (τ (i+1)) t))|≤_
  rw [labMovingFieldTotal_extend S D q a t T ht (hf t) (hf T),Finset.sum_congr rfl H,Finset.sum_comm,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _≤∑v∈J,K*(d:ℝ):=by
      apply Finset.sum_le_sum
      intro v hv
      by_cases hvt:v≤t
      · rw [if_pos hvt]
        have hv0:0<v:=(hJ v hv).1
        have hvT:v≤T:=(hJ v hv).2
        have hI:(v:ℝ)∈Ioc (τ 0:ℝ) (τ (n+1):ℝ):=by
          rw [h0,hT,NNReal.coe_zero]
          exact ⟨NNReal.coe_pos.mpr hv0,NNReal.coe_le_coe.mpr hvT⟩
        obtain ⟨i,hi,hvi⟩:=orderedPartition_cover τ (n+1) (v:ℝ) hI
        have hvi':τ i<v∧v≤τ (i+1)∧v≤t:=⟨NNReal.coe_lt_coe.mp hvi.1,NNReal.coe_le_coe.mp hvi.2,hvt⟩
        rw [Finset.sum_eq_single i,if_pos hvi']
        · have H:=labMovingFieldAt_diff S q K hK hLip a v v (τ i)
          rw [abs_of_nonneg (sub_nonneg.mpr hvi.1.le)] at H
          have hd:((τ (i+1):NNReal):ℝ)-(τ i:ℝ)=(d:ℝ):=by unfold τ;rw [rankMeshTime_succ];push_cast;ring
          exact H.trans (mul_le_mul_of_nonneg_left (by linarith [hvi.2,hd]) hK)
        · intro j hj hne
          apply if_neg
          intro hjv
          exact hne (labPieceTime_disjoint τ hτ (v:ℝ) j i ⟨NNReal.coe_lt_coe.mpr hjv.1,NNReal.coe_le_coe.mpr hjv.2.1⟩ hvi)
        · exact fun h=>False.elim (h hi)
      · rw [if_neg hvt,Finset.sum_eq_zero fun i hi=>if_neg fun h=>hvt h.2.2,sub_zero,abs_zero]
        positivity
    _=_:=by rw [labFieldCount_eqCard S D a T (hf T)];simp [J,nsmul_eq_mul];ring
#print axioms labMovingFieldTotal_extend
#print axioms labTimeClip_interval_iff
#print axioms labMovingFieldAt_diff
#print axioms labMovingFieldTotal_meshError
end
end ASEP1D
