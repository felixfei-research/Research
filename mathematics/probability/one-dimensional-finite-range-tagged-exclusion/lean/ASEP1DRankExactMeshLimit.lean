import ASEP1DActualRankStepSmallInterval
import ASEP1DRankStepMeshSecondMoment
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
def rankMeshWidth (s t:NNReal) (n:ℕ):NNReal:=(t-s)/(n+1)
def actualRankStepSigned (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (s d:NNReal):ℝ:=
  rankStepTest S (asepFiniteRangeMarkedJointRegularization (embeddedSupport S) a s)
    (asepFiniteRangeMarkedJointRegularization (embeddedSupport S) a (s+d))
def actualRankMeshSum (S:Finset ℤ) (s t:NNReal) (n:ℕ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):ℝ:=
  ∑i∈Finset.range (n+1),actualRankStepSigned S a (rankMeshTime s (rankMeshWidth s t n) i) (rankMeshWidth s t n)
theorem rankMeshWidth_pos (s t:NNReal) (hst:s<t) (n:ℕ):0<rankMeshWidth s t n:=by
  unfold rankMeshWidth
  exact div_pos (tsub_pos_of_lt hst) (by positivity)
theorem rankMeshWidth_mul (s t:NNReal) (n:ℕ):(n+1:NNReal)*rankMeshWidth s t n=t-s:=by
  unfold rankMeshWidth
  rw [mul_div_cancel₀ _ (by positivity)]
theorem rankMeshWidth_le (s t:NNReal) (n:ℕ):rankMeshWidth s t n≤t-s:=by
  unfold rankMeshWidth
  apply div_le_self (zero_le _)
  exact le_add_of_nonneg_left (zero_le (n:NNReal))
theorem rankMeshWidth_small (s t:NNReal) (hst:s≤t) (δ:ℝ) (hδ:0<δ):
    ∀ᶠn:ℕ in atTop,(rankMeshWidth s t n:ℝ)<δ:=by
  obtain ⟨N,hN⟩:=exists_nat_gt (((t:ℝ)-(s:ℝ))/δ)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hN':(N:ℝ)≤n:=by exact_mod_cast hn
  change ((t-s:NNReal):ℝ)/((n:ℝ)+1)<δ
  rw [NNReal.coe_sub hst,div_lt_iff₀ (by positivity)]
  have hh:((t:ℝ)-(s:ℝ))/δ<(n:ℝ)+1:=by linarith
  exact (div_lt_iff₀ hδ).mp hh |>.trans_eq (mul_comm _ _)
theorem rankMeshTime_end (s t:NNReal) (hst:s≤t) (n:ℕ):rankMeshTime s (rankMeshWidth s t n) (n+1)=t:=by
  unfold rankMeshTime
  push_cast
  rw [rankMeshWidth_mul,add_tsub_cancel_of_le hst]
theorem actualRankMeshSum_measurable (S:Finset ℤ) (s t:NNReal) (n:ℕ):Measurable (actualRankMeshSum S s t n):=by
  unfold actualRankMeshSum
  apply Finset.measurable_sum
  intro i _
  exact (rankStepTest_jointMeasurable S).comp ((asepFiniteRangeMarkedJointRegularizationMeasurable _ _).prodMk (asepFiniteRangeMarkedJointRegularizationMeasurable _ _))
theorem actualRankMeshSum_eventuallyExact (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (s t:NNReal) (hst:s≤t):
    ∀ᵐa ∂pathLaw S ρ hρ hρ1 p hp,∀ᶠn:ℕ in atTop,
      actualRankMeshSum S s t n a=(actualOrderRank S a t-actualOrderRank S a s:ℤ):=by
  filter_upwards [actualRankStepSmallIntervalAE S hS ρ hρ hρ1 p hp] with a hsmall
  obtain ⟨δ,hδ,h⟩:=hsmall t
  filter_upwards [rankMeshWidth_small s t hst δ hδ] with n hn
  let d:=rankMeshWidth s t n
  have he:rankMeshTime s d (n+1)=t:=rankMeshTime_end s t hst n
  have hfirst:rankMeshTime s d 0=s:=by simp [rankMeshTime]
  have hh:∀i∈Finset.range (n+1),actualRankStepSigned S a (rankMeshTime s d i) d=
    (actualOrderRank S a (rankMeshTime s d (i+1))-actualOrderRank S a (rankMeshTime s d i):ℤ):=by
    intro i hi
    have hi':i+1≤n+1:=Nat.succ_le_of_lt (Finset.mem_range.mp hi)
    have hT:rankMeshTime s d (i+1)≤t:=by
      rw [←he];unfold rankMeshTime;gcongr
    have hs:rankMeshTime s d i≤rankMeshTime s d (i+1):=by rw [rankMeshTime_succ];exact le_add_of_nonneg_right (zero_le d)
    have hwidth:((rankMeshTime s d (i+1):NNReal):ℝ)-(rankMeshTime s d i:ℝ)<δ:=by
      rw [rankMeshTime_succ,NNReal.coe_add,add_sub_cancel_left];exact hn
    unfold actualRankStepSigned
    rw [←rankMeshTime_succ]
    exact h (rankMeshTime s d i) (rankMeshTime s d (i+1)) hs hT hwidth
  unfold actualRankMeshSum
  rw [Finset.sum_congr rfl hh,←Int.cast_sum]
  congr 1
  have H:=Finset.sum_range_sub (fun i=>actualOrderRank S a (rankMeshTime s d i)) (n+1)
  rw [he,hfirst] at H
  exact H
#print axioms rankMeshWidth_pos
#print axioms rankMeshWidth_mul
#print axioms rankMeshWidth_le
#print axioms rankMeshWidth_small
#print axioms rankMeshTime_end
#print axioms actualRankMeshSum_measurable
#print axioms actualRankMeshSum_eventuallyExact
end
end ASEP1D
