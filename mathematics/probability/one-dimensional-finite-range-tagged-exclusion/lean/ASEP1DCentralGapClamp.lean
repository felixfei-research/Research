import ASEP1DCentralGapBoundedJump
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 8000000
theorem centralGap_clamp_eq (η:ℤ→Bool) (hη:labTwoSided η) (K:ℕ):
    gapSequence (orderClamp (K:ℤ) η) 0=min K (gapSequence η 0):=by
  change nextGap (orderClamp (K:ℤ) η) 0=min K (nextGap η 0)
  let N:=nextGap η 0
  have hn:=hasNext_of_unbounded η hη.1 0
  have hc:=hasNext_of_unbounded (orderClamp (K:ℤ) η) (orderClamp_twoSided (K:ℤ) η).1 0
  apply (nextGap_eq_iff _ 0 hc _).2
  constructor
  · by_cases hKN:K≤N
    · rw [min_eq_left hKN]
      unfold orderClamp
      have h:¬|unsqueeze (0+(K:ℤ))|≤(K:ℤ):=by rw [zero_add,unsqueeze,if_pos (by omega),abs_of_nonneg (by omega)];omega
      rw [if_neg h]
    · have hNK:N<K:=by omega
      rw [min_eq_right hNK.le]
      unfold orderClamp
      have h:|unsqueeze (0+(N:ℤ))|≤(K:ℤ):=by rw [zero_add,unsqueeze,if_pos (by omega),abs_of_nonneg (by omega)];omega
      rw [if_pos h]
      exact nextGap_spec η 0 hn
  · intro m hm
    have hmK:m<K:=hm.trans_le (min_le_left _ _)
    have hmN:m<N:=hm.trans_le (min_le_right _ _)
    unfold orderClamp
    have h:|unsqueeze (0+(m:ℤ))|≤(K:ℤ):=by rw [zero_add,unsqueeze,if_pos (by omega),abs_of_nonneg (by omega)];omega
    rw [if_pos h]
    exact nextGap_min η 0 hn m hmN
def centralGapClipped (K:ℕ) (η:ℤ→Bool):ℝ:=gapSequence (orderClamp (K:ℤ) η) 0
theorem centralGapClipped_exact (K:ℕ) (η:ℤ→Bool) (hη:labTwoSided η):
    centralGapClipped K η=(min K (gapSequence η 0):ℕ):=by unfold centralGapClipped;rw [centralGap_clamp_eq η hη]
theorem centralGapClipped_support (K:ℕ):orderPhysicalSupport (K:ℤ) (centralGapClipped K):=orderClamp_cylinder (K:ℤ) (fun η=>(gapSequence η 0:ℝ))
theorem centralGapClipped_measurable (K:ℕ):Measurable (centralGapClipped K):=
  (measurable_of_countable (fun n:ℕ=>(n:ℝ))).comp ((measurable_pi_apply (0:ℤ)).comp (gapSequence_measurable.comp (orderClamp_measurable (K:ℤ))))
theorem centralGapClipped_bound (K:ℕ) (η:ℤ→Bool):|centralGapClipped K η|≤K:=by
  have h:gapSequence (orderClamp (K:ℤ) η) 0≤K:=by
    change nextGap (orderClamp (K:ℤ) η) 0≤K
    by_contra! H
    have e:=nextGap_min _ 0 (hasNext_of_unbounded _ (orderClamp_twoSided (K:ℤ) η).1 0) K H
    unfold orderClamp at e
    have h:¬|unsqueeze (0+(K:ℤ))|≤(K:ℤ):=by rw [zero_add,unsqueeze,if_pos (by omega),abs_of_nonneg (by omega)];omega
    rw [if_neg h] at e
    contradiction
  unfold centralGapClipped
  rw [abs_of_nonneg (by positivity)]
  exact_mod_cast h
#print axioms centralGap_clamp_eq
#print axioms centralGapClipped_exact
#print axioms centralGapClipped_support
#print axioms centralGapClipped_measurable
#print axioms centralGapClipped_bound
end
end ASEP1D
