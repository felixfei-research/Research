import ASEP1DRankNaturalPast
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem actualRankMeshSum_eventuallyExact_of_small (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S))
    (s t:NNReal) (hst:s≤t)
    (hsmall:∀T:NNReal,∃δ:ℝ,0<δ∧∀s t:NNReal,s≤t→t≤T→(t:ℝ)-(s:ℝ)<δ→
        rankStepTest S (asepFiniteRangeMarkedJointRegularization (embeddedSupport S) a s)
          (asepFiniteRangeMarkedJointRegularization (embeddedSupport S) a t)=
             (actualOrderRank S a t-actualOrderRank S a s:ℤ)):
    ∀ᶠn:ℕ in atTop,
      actualRankMeshSum S s t n a=(actualOrderRank S a t-actualOrderRank S a s:ℤ):=by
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
def actualRankAdapted (S:Finset ℤ) (t:NNReal) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):ℝ:=
  limsup (fun n:ℕ=>actualRankMeshSum S 0 t n a) atTop
theorem actualRankMeshSum_adapted (S:Finset ℤ) (t:NNReal) (n:ℕ):
    @Measurable _ _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) t) _ (actualRankMeshSum S 0 t n):=by
  letI:MeasurableSpace (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):=asepFiniteRangeMarkedNaturalPast (embeddedSupport S) t
  let d:=rankMeshWidth 0 t n
  have he:rankMeshTime 0 d (n+1)=t:=rankMeshTime_end 0 t (zero_le _) n
  change Measurable (fun a=>∑i∈Finset.range (n+1),actualRankStepSigned S a (rankMeshTime 0 d i) d)
  apply Finset.measurable_sum
  intro i hi
  have h1:rankMeshTime 0 d (i+1)≤t:=by rw [←he];unfold rankMeshTime;gcongr;exact Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have h2:rankMeshTime 0 d i≤t:=(by rw [rankMeshTime_succ];exact le_add_of_nonneg_right (zero_le d):rankMeshTime 0 d i≤rankMeshTime 0 d (i+1)).trans h1
  have h3:rankMeshTime 0 d i+d≤t:=by rwa [←rankMeshTime_succ]
  exact (rankStepTest_jointMeasurable S).comp ((asepFiniteRangeMarkedNaturalPastEvaluation _ t _ h2).prodMk (asepFiniteRangeMarkedNaturalPastEvaluation _ t _ h3))
theorem actualRankAdapted_measurable (S:Finset ℤ) (t:NNReal):
    @StronglyMeasurable _ _ _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) t) (actualRankAdapted S t):=by
  letI:MeasurableSpace (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):=asepFiniteRangeMarkedNaturalPast (embeddedSupport S) t
  exact (Measurable.limsup (fun n=>actualRankMeshSum_adapted S t n)).stronglyMeasurable
theorem actualRankAdapted_exactAllAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀t:NNReal,actualRankAdapted S t a=(↑(actualOrderRank S a t-actualOrderRank S a 0):ℝ):=by
  filter_upwards [actualRankStepSmallIntervalAE S hS ρ hρ hρ1 p hp] with a ha
  intro t
  have H:=actualRankMeshSum_eventuallyExact_of_small S a 0 t (zero_le _) ha
  unfold actualRankAdapted
  apply Tendsto.limsup_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [H] with n hn
  exact hn.symm
#print axioms actualRankMeshSum_eventuallyExact_of_small
#print axioms actualRankMeshSum_adapted
#print axioms actualRankAdapted_measurable
#print axioms actualRankAdapted_exactAllAE
end
end ASEP1D
