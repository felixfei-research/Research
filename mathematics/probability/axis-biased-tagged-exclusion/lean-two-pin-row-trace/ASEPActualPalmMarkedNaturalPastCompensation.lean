import ASEPActualPalmMarkedIntegratedRate
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmMarkedPastEventCompensation (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (i:Fin 4) (s d:NNReal) (B:Set ActualPalmMarkedRealTimePath)
    (hB:B∈actualPalmMarkedPastEvents s):
    (∫a in B,actualPalmMarkedCompensatedIncrement p i s d a ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)=0:=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  have h1:Integrable (fun a:ActualPalmMarkedRealTimePath=>(actualPalmMarkedCountRegularization a (s+d) i:ℝ)) μ:=actualPalmMarkedCountIntegrable ρ hρ hρ1 p hp hpos i (s+d)
  have h2:Integrable (fun a:ActualPalmMarkedRealTimePath=>(actualPalmMarkedCountRegularization a s i:ℝ)) μ:=actualPalmMarkedCountIntegrable ρ hρ hρ1 p hp hpos i s
  have h3:=actualPalmMarkedIntegratedRateIntegrable μ p hp i s d
  obtain ⟨S,hs,hS,A,hA,rfl⟩:=hB
  have H:=actualPalmMarkedHistoryFullCountCompensation ρ hρ hρ1 p hp hpos (actualPalmMarkedTimeSize S)
    (actualPalmMarkedTimeGrid S ⟨s,hs⟩) (actualPalmMarkedTimeGrid S ⟨s,hs⟩).strictMono d A hA i
  dsimp only at H
  rw [actualPalmMarkedTimeGridLast S s hs hS] at H
  change (∫a in actualPalmMarkedHistoryEval S ⟨s,hs⟩ ⁻¹' A,actualPalmMarkedIntegratedRate p i s d a ∂μ)=
    (∫a in actualPalmMarkedHistoryEval S ⟨s,hs⟩ ⁻¹' A,(actualPalmMarkedCountRegularization a (s+d) i:ℝ) ∂μ)-
    (∫a in actualPalmMarkedHistoryEval S ⟨s,hs⟩ ⁻¹' A,(actualPalmMarkedCountRegularization a s i:ℝ) ∂μ) at H
  let B:=actualPalmMarkedHistoryEval S ⟨s,hs⟩ ⁻¹' A
  let f1:=fun a:ActualPalmMarkedRealTimePath=>(actualPalmMarkedCountRegularization a (s+d) i:ℝ)
  let f2:=fun a:ActualPalmMarkedRealTimePath=>(actualPalmMarkedCountRegularization a s i:ℝ)
  let g:=actualPalmMarkedIntegratedRate p i s d
  change (∫a in B,((f1-f2)-g) a ∂μ)=0
  have H1:Integrable f1 (μ.restrict B):=h1.integrableOn
  have H2:Integrable f2 (μ.restrict B):=h2.integrableOn
  have HG:Integrable g (μ.restrict B):=h3.integrableOn
  calc
    _=(∫a in B,(f1-f2) a ∂μ)-(∫a in B,g a ∂μ):=integral_sub (H1.sub H2) HG
    _=(∫a in B,f1 a ∂μ)-(∫a in B,f2 a ∂μ)-(∫a in B,g a ∂μ):=congrArg (fun x:ℝ=>x-(∫a in B,g a ∂μ)) (integral_sub H1 H2)
    _=0:=sub_eq_zero.mpr H.symm

theorem actualPalmMarkedNaturalPastCompensation (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (i:Fin 4) (s d:NNReal) (B:Set ActualPalmMarkedRealTimePath)
    (hB:@MeasurableSet ActualPalmMarkedRealTimePath (actualPalmMarkedNaturalPast s) B):
    (∫a in B,actualPalmMarkedCompensatedIncrement p i s d a ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)=0:=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  let f:=actualPalmMarkedCompensatedIncrement p i s d
  have hI:Integrable f μ:=actualPalmMarkedCompensatedIncrementIntegrable ρ hρ hρ1 p hp hpos i s d
  have h0:(∫a,f a ∂μ)=0:=by
    have H:=actualPalmMarkedPastEventCompensation ρ hρ hρ1 p hp hpos i s d univ (actualPalmMarkedPastEventsUniv s)
    simpa only [Measure.restrict_univ] using H
  change (∫a in B,f a ∂μ)=0
  apply @MeasurableSpace.induction_on_inter ActualPalmMarkedRealTimePath (actualPalmMarkedNaturalPast s) (fun B _=>(∫a in B,f a ∂μ)=0)
    (actualPalmMarkedPastEvents s) rfl (actualPalmMarkedPastEventsPiSystem s) _ _ _ _ B hB
  · simp
  · intro B hB
    exact actualPalmMarkedPastEventCompensation ρ hρ hρ1 p hp hpos i s d B hB
  · intro B hB H
    have hM:MeasurableSet B:=actualPalmMarkedNaturalPastLE s B hB
    have E:=integral_add_compl hM hI
    rw [H,zero_add,h0] at E
    exact E
  · intro C hC hM H
    rw [integral_iUnion (fun j=>actualPalmMarkedNaturalPastLE s _ (hM j)) hC hI.integrableOn]
    simp_rw [H,tsum_zero]

#print axioms actualPalmMarkedPastEventCompensation
#print axioms actualPalmMarkedNaturalPastCompensation
end
end ASEPTwoPin
