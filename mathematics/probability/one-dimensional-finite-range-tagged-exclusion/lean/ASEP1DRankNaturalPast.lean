import ASEP1DActualRankCompensation
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem actualRankIncrement_integrable (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (s t:NNReal) (hst:s≤t):
    Integrable (fun a=>(↑(actualOrderRank S a t-actualOrderRank S a s):ℝ)) (pathLaw S ρ hρ hρ1 p hp):=by
  haveI:IsProbabilityMeasure (pathLaw S ρ hρ hρ1 p hp):=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  rcases eq_or_lt_of_le hst with rfl|h
  · simp
  · exact (actualRankIncrement_meshL1 S hS ρ hρ hρ1 p hp hpos s t h).1.integrable (by norm_num)
theorem actualRank_naturalPast_compensation (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (s t:NNReal) (hst:s≤t) (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)))
    (hB:@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s) B):
    (∫a in B,(↑(actualOrderRank S a t-actualOrderRank S a s):ℝ)-actualRankDriftIntegral S p a s t ∂pathLaw S ρ hρ hρ1 p hp)=0:=by
  let D:=embeddedSupport S
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let f:=fun a:ASEPFiniteRangeMarkedRealTimePath D=>(↑(actualOrderRank S a t-actualOrderRank S a s):ℝ)-actualRankDriftIntegral S p a s t
  have hI1:=actualRankIncrement_integrable S hS ρ hρ hρ1 p hp hpos s t hst
  have hI2:=actualRankDriftIntegral_integrable S ρ hρ hρ1 p hp s t hst
  have hI:Integrable f μ:=hI1.sub hI2
  have h0:∀B∈asepFiniteRangeMarkedPastEvents D s,(∫a in B,f a ∂μ)=0:=by
    intro B hB
    change (∫a in B,(↑(actualOrderRank S a t-actualOrderRank S a s):ℝ)-actualRankDriftIntegral S p a s t ∂μ)=0
    rw [integral_sub hI1.integrableOn hI2.integrableOn]
    exact sub_eq_zero.mpr (actualRank_history_compensation S hS ρ hρ hρ1 p hp hpos s t hst B hB)
  have H0:(∫a,f a ∂μ)=0:=by simpa only [Measure.restrict_univ] using h0 univ (asepFiniteRangeMarkedPastEventsUniv D s)
  change (∫a in B,f a ∂μ)=0
  apply @MeasurableSpace.induction_on_inter (ASEPFiniteRangeMarkedRealTimePath D) (asepFiniteRangeMarkedNaturalPast D s) (fun B _=>(∫a in B,f a ∂μ)=0)
    (asepFiniteRangeMarkedPastEvents D s) rfl (asepFiniteRangeMarkedPastEventsPiSystem D s) _ _ _ _ B hB
  · simp
  · exact h0
  · intro B hB H
    have hM:MeasurableSet B:=asepFiniteRangeMarkedNaturalPastLE D s B hB
    have E:=integral_add_compl hM hI
    rw [H,zero_add,H0] at E
    exact E
  · intro C hC hM H
    rw [integral_iUnion (fun j=>asepFiniteRangeMarkedNaturalPastLE D s _ (hM j)) hC hI.integrableOn]
    calc
      _=∑'j:ℕ,(0:ℝ):=tsum_congr H
      _=0:=tsum_zero
#print axioms actualRankIncrement_integrable
#print axioms actualRank_naturalPast_compensation
end
end ASEP1D
