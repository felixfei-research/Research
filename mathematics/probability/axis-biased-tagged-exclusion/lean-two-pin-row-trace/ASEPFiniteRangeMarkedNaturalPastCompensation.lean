import ASEPFiniteRangeMarkedIntegratedRate
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem asepFiniteRangeMarkedPastEventCompensation (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
(i:{z:Site // z∈D}) (s d:NNReal) (B:Set (ASEPFiniteRangeMarkedRealTimePath D))
    (hB:B∈asepFiniteRangeMarkedPastEvents D s):
    (∫a in B,asepFiniteRangeMarkedCompensatedIncrement D p i s d a ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)=0:=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  have h1:Integrable (fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>(asepFiniteRangeMarkedCountRegularization D a (s+d) i:ℝ)) μ:=asepFiniteRangeMarkedCountIntegrable D ρ hρ hρ1 p hp i (s+d)
  have h2:Integrable (fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>(asepFiniteRangeMarkedCountRegularization D a s i:ℝ)) μ:=asepFiniteRangeMarkedCountIntegrable D ρ hρ hρ1 p hp i s
  have h3:=asepFiniteRangeMarkedIntegratedRateIntegrable D μ p hp i s d
  obtain ⟨S,hs,hS,A,hA,rfl⟩:=hB
  have H:=asepFiniteRangeMarkedHistoryFullCountCompensation D ρ hρ hρ1 p hp (actualPalmMarkedTimeSize S)
    (actualPalmMarkedTimeGrid S ⟨s,hs⟩) (actualPalmMarkedTimeGrid S ⟨s,hs⟩).strictMono d A hA i
  dsimp only at H
  rw [actualPalmMarkedTimeGridLast S s hs hS] at H
  change (∫a in asepFiniteRangeMarkedHistoryEval D S ⟨s,hs⟩ ⁻¹' A,asepFiniteRangeMarkedIntegratedRate D p i s d a ∂μ)=
    (∫a in asepFiniteRangeMarkedHistoryEval D S ⟨s,hs⟩ ⁻¹' A,(asepFiniteRangeMarkedCountRegularization D a (s+d) i:ℝ) ∂μ)-
    (∫a in asepFiniteRangeMarkedHistoryEval D S ⟨s,hs⟩ ⁻¹' A,(asepFiniteRangeMarkedCountRegularization D a s i:ℝ) ∂μ) at H
  let B:=asepFiniteRangeMarkedHistoryEval D S ⟨s,hs⟩ ⁻¹' A
  let f1:=fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>(asepFiniteRangeMarkedCountRegularization D a (s+d) i:ℝ)
  let f2:=fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>(asepFiniteRangeMarkedCountRegularization D a s i:ℝ)
  let g:=asepFiniteRangeMarkedIntegratedRate D p i s d
  change (∫a in B,((f1-f2)-g) a ∂μ)=0
  have H1:Integrable f1 (μ.restrict B):=h1.integrableOn
  have H2:Integrable f2 (μ.restrict B):=h2.integrableOn
  have HG:Integrable g (μ.restrict B):=h3.integrableOn
  calc
    _=(∫a in B,(f1-f2) a ∂μ)-(∫a in B,g a ∂μ):=integral_sub (H1.sub H2) HG
    _=(∫a in B,f1 a ∂μ)-(∫a in B,f2 a ∂μ)-(∫a in B,g a ∂μ):=congrArg (fun x:ℝ=>x-(∫a in B,g a ∂μ)) (integral_sub H1 H2)
    _=0:=sub_eq_zero.mpr H.symm

theorem asepFiniteRangeMarkedNaturalPastCompensation (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
(i:{z:Site // z∈D}) (s d:NNReal) (B:Set (ASEPFiniteRangeMarkedRealTimePath D))
    (hB:@MeasurableSet (ASEPFiniteRangeMarkedRealTimePath D) (asepFiniteRangeMarkedNaturalPast D s) B):
    (∫a in B,asepFiniteRangeMarkedCompensatedIncrement D p i s d a ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)=0:=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  let f:=asepFiniteRangeMarkedCompensatedIncrement D p i s d
  have hI:Integrable f μ:=asepFiniteRangeMarkedCompensatedIncrementIntegrable D ρ hρ hρ1 p hp i s d
  have h0:(∫a,f a ∂μ)=0:=by
    have H:=asepFiniteRangeMarkedPastEventCompensation D ρ hρ hρ1 p hp i s d univ (asepFiniteRangeMarkedPastEventsUniv D s)
    simpa only [Measure.restrict_univ] using H
  change (∫a in B,f a ∂μ)=0
  apply @MeasurableSpace.induction_on_inter (ASEPFiniteRangeMarkedRealTimePath D) (asepFiniteRangeMarkedNaturalPast D s) (fun B _=>(∫a in B,f a ∂μ)=0)
    (asepFiniteRangeMarkedPastEvents D s) rfl (asepFiniteRangeMarkedPastEventsPiSystem D s) _ _ _ _ B hB
  · simp
  · intro B hB
    exact asepFiniteRangeMarkedPastEventCompensation D ρ hρ hρ1 p hp i s d B hB
  · intro B hB H
    have hM:MeasurableSet B:=asepFiniteRangeMarkedNaturalPastLE D s B hB
    have E:=integral_add_compl hM hI
    rw [H,zero_add,h0] at E
    exact E
  · intro C hC hM H
    rw [integral_iUnion (fun j=>asepFiniteRangeMarkedNaturalPastLE D s _ (hM j)) hC hI.integrableOn]
    simp_rw [H,tsum_zero]

#print axioms asepFiniteRangeMarkedPastEventCompensation
#print axioms asepFiniteRangeMarkedNaturalPastCompensation
end
end ASEPTwoPin
