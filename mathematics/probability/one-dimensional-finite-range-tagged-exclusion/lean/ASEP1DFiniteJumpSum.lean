import ASEP1DActualCutCurrent
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
def jumpDeltaInt (f:NNReal→ℤ) (t:NNReal):ℤ:=f t-localLeftValue f t
def finiteJumpPrefix (f:NNReal→ℤ) (J:Finset NNReal) (t:NNReal):ℤ:=
  ∑s∈J,if s≤t then jumpDeltaInt f s else 0
theorem finiteJumpPrefix_near (f:NNReal→ℤ) (J:Finset NNReal) (t v:NNReal)
    (h:∀s∈J,s≠t→(s≤v↔s≤t)):
    finiteJumpPrefix f J t-finiteJumpPrefix f J v=
      if t∈J ∧ v<t then jumpDeltaInt f t else 0:=by
  unfold finiteJumpPrefix
  rw [←Finset.sum_sub_distrib]
  have he:∀s∈J,(if s≤t then jumpDeltaInt f s else 0)-(if s≤v then jumpDeltaInt f s else 0)=
      if s=t then (if v<t then jumpDeltaInt f t else 0) else 0:=by
    intro s hs
    by_cases he:s=t
    · subst s
      by_cases hv:v<t
      · simp [hv,not_le.mpr hv]
      · simp [hv,le_of_not_gt hv]
    · simp [h s hs he,he]
  rw [Finset.sum_congr rfl he,Finset.sum_ite_eq']
  split_ifs <;> simp_all
theorem finiteJumpPrefix_indicatorStable (J:Finset NNReal) (t:NNReal):
    ∀ᶠv in 𝓝 t,∀s∈J,s≠t→(s≤v↔s≤t):=by
  rw [Finset.eventually_all]
  intro s hs
  by_cases he:s=t
  · exact Eventually.of_forall fun _ h=>False.elim (h he)
  · rcases lt_or_gt_of_ne he with h|h
    · filter_upwards [Ioi_mem_nhds h] with v hv
      intro _
      exact ⟨fun _=>h.le,fun _=>hv.le⟩
    · filter_upwards [Iio_mem_nhds h] with v hv
      intro _
      exact ⟨fun h' =>False.elim (not_le_of_gt hv h'),fun h'=>False.elim (not_le_of_gt h h')⟩
theorem finiteJumpSumInt (f:NNReal→ℤ) (T:NNReal) (J:Finset NNReal)
    (hL:∀t:NNReal,0<t→∃b,leftConstantAt f t b)
    (hR:∀t:NNReal,∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→f v=f t)
    (hJ:∀t:NNReal,t≤T→localHasJump f t→t∈J)
    (hpos:∀t∈J,0<t) (hT:∀t∈J,t≤T):
    f T-f 0=∑t∈J,jumpDeltaInt f t:=by
  let g:=fun t=>f t-finiteJumpPrefix f J t
  have hg:ContinuousOn g (Set.Icc 0 T):=by
    intro t ht
    obtain ⟨r,hr,hR'⟩:=hR t
    have hc:=finiteJumpPrefix_indicatorStable J t
    by_cases h0:0<t
    · obtain ⟨b,l,hl,hL'⟩:=hL t h0
      have he:b=localLeftValue f t:=(localLeftValue_eq f t ⟨l,hl,hL'⟩).symm
      apply ContinuousWithinAt.congr_of_eventuallyEq (continuousWithinAt_const (b:=g t)) _ rfl
      have hn:∀ᶠv in 𝓝 t,v∈Set.Ioo l r:=Ioo_mem_nhds hl hr
      filter_upwards [hn.filter_mono nhdsWithin_le_nhds,hc.filter_mono nhdsWithin_le_nhds] with v hv hvs
      have hd:=finiteJumpPrefix_near f J t v hvs
      by_cases hvt:v<t
      · have hf:=hL' v hv.1 hvt
        have hd':finiteJumpPrefix f J t-finiteJumpPrefix f J v=jumpDeltaInt f t:=by
          by_cases hj:t∈J
          · simpa [hj,hvt] using hd
          · have hn:¬localHasJump f t:=fun H=>hj (hJ t ht.2 H)
            have hh:f t=localLeftValue f t:=by
              by_contra hn';exact hn ((localHasJump_iff_leftValue f t (hL t h0)).mpr hn')
            simp [hj,hvt] at hd
            unfold jumpDeltaInt;omega
        unfold g jumpDeltaInt at *
        omega
      · have hf:=hR' v (le_of_not_gt hvt) hv.2
        simp [hvt] at hd
        unfold g
        omega
    · have ht0:t=0:=le_antisymm (le_of_not_gt h0) bot_le
      subst t
      apply ContinuousWithinAt.congr_of_eventuallyEq (continuousWithinAt_const (b:=g 0)) _ rfl
      have hn:∀ᶠv in 𝓝 (0:NNReal),v∈Set.Iio r:=Iio_mem_nhds hr
      filter_upwards [hn.filter_mono nhdsWithin_le_nhds,hc.filter_mono nhdsWithin_le_nhds] with v hv hvs
      have hf:=hR' v bot_le hv
      have hd:=finiteJumpPrefix_near f J 0 v hvs
      simp at hd
      unfold g
      omega
  have hsub:((g '' Set.Icc (0:NNReal) T):Set ℤ).Subsingleton:=(isPreconnected_Icc.image g hg).subsingleton
  have h0:g 0∈g '' Set.Icc (0:NNReal) T:=⟨0,⟨rfl.le,bot_le⟩,rfl⟩
  have h1:g T∈g '' Set.Icc (0:NNReal) T:=⟨T,⟨bot_le,rfl.le⟩,rfl⟩
  have he:=hsub h1 h0
  have hs0:finiteJumpPrefix f J 0=0:=by
    unfold finiteJumpPrefix;apply Finset.sum_eq_zero;intro t ht;simp [not_le.mpr (hpos t ht)]
  have hsT:finiteJumpPrefix f J T=∑t∈J,jumpDeltaInt f t:=by
    unfold finiteJumpPrefix;apply Finset.sum_congr rfl;intro t ht;simp [hT t ht]
  unfold g at he
  rw [hs0,hsT] at he
  omega
#print axioms finiteJumpPrefix_near
#print axioms finiteJumpPrefix_indicatorStable
#print axioms finiteJumpSumInt
end
end ASEP1D
