import ASEPActualPalmMarkedHistorySupExpectation
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmMarkedHistorySupExpectationAtStart (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (n:ℕ) (τ:Fin (n+1)→NNReal) (hτ:StrictMono τ)
    (A:Set (Fin (n+1)→ActualPalmMarkedState)) (hA:MeasurableSet A) (F:actualPalmMarkedSupClosure):
    (∫a in (fun a:ActualPalmMarkedRealTimePath=>fun j=>actualPalmMarkedPathState a (τ j)) ⁻¹' A,
      (F.1 (actualPalmMarkedPathState a (τ (Fin.last n)))).re ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)=
    ∫h in A,(F.1 (h (Fin.last n))).re ∂actualPalmMarkedFiniteGridLaw ρ hρ hρ1 p hp n τ hτ.monotone:=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  let ν:=actualPalmMarkedFiniteGridLaw ρ hρ hρ1 p hp n τ hτ.monotone
  let r:=fun a:ActualPalmMarkedRealTimePath=>fun j=>actualPalmMarkedPathState a (τ j)
  let G:=fun h:Fin (n+1)→ActualPalmMarkedState=>(F.1 (h (Fin.last n))).re
  have hr:Measurable r:=measurable_pi_lambda _ fun _=>actualPalmMarkedPathStateMeasurable _
  have hG:Measurable G:=Complex.continuous_re.measurable.comp ((actualPalmMarkedSupObservableMeasurable F).comp (measurable_pi_apply _))
  change (∫a in r ⁻¹' A,G (r a) ∂μ)=∫h in A,G h ∂ν
  rw [←integral_indicator (hA.preimage hr),←integral_indicator hA]
  have he:(r ⁻¹' A).indicator (fun a=>G (r a))=(fun a=>A.indicator G (r a)):=by
    funext a
    by_cases h:r a∈A <;> simp [h]
  rw [he,←integral_map hr.aemeasurable (hG.indicator hA).stronglyMeasurable.aestronglyMeasurable]
  exact congrArg (fun ν=>∫h,A.indicator G h ∂ν) (actualPalmMarkedRealTimeOrderedGrid ρ hρ hρ1 p hp n τ hτ)

theorem actualPalmMarkedHistoryRegularizedSupExpectation (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (n:ℕ) (τ:Fin (n+1)→NNReal) (hτ:StrictMono τ) (t:NNReal) (ht:τ (Fin.last n)≤t)
    (A:Set (Fin (n+1)→ActualPalmMarkedState)) (hA:MeasurableSet A)
    (F:actualPalmMarkedSupClosure) (hF:∀u,0≤(F.1 u).re):
    (∫a in (fun a:ActualPalmMarkedRealTimePath=>fun j=>actualPalmMarkedJointRegularization a (τ j)) ⁻¹' A,
      (F.1 (actualPalmMarkedJointRegularization a t)).re ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)=
    ∫h in A,((actualPalmMarkedSupTime p hp ((t:ℝ)-(τ (Fin.last n):ℝ)) F).1 (h (Fin.last n))).re
      ∂actualPalmMarkedFiniteGridLaw ρ hρ hρ1 p hp n τ hτ.monotone:=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  let B:=(fun a:ActualPalmMarkedRealTimePath=>fun j=>actualPalmMarkedJointRegularization a (τ j)) ⁻¹' A
  let C:=(fun a:ActualPalmMarkedRealTimePath=>fun j=>actualPalmMarkedPathState a (τ j)) ⁻¹' A
  have hB:MeasurableSet B:=hA.preimage (measurable_pi_lambda _ fun _=>actualPalmMarkedJointRegularizationMeasurable _)
  have hC:MeasurableSet C:=hA.preimage (measurable_pi_lambda _ fun _=>actualPalmMarkedPathStateMeasurable _)
  have he:(∫a in B,(F.1 (actualPalmMarkedJointRegularization a t)).re ∂μ)=
      ∫a in C,(F.1 (actualPalmMarkedPathState a t)).re ∂μ:=by
    rw [←integral_indicator hB,←integral_indicator hC]
    apply integral_congr_ae
    have H:∀ᵐa∂μ,∀j,actualPalmMarkedJointRegularization a (τ j)=actualPalmMarkedPathState a (τ j):=by
      rw [ae_all_iff]
      exact fun j=>actualPalmMarkedJointModification ρ hρ hρ1 p hp hpos _
    filter_upwards [H,actualPalmMarkedJointModification ρ hρ hρ1 p hp hpos t] with a h ha
    have h':(fun j=>actualPalmMarkedJointRegularization a (τ j))=(fun j=>actualPalmMarkedPathState a (τ j)):=funext h
    have hBC:a∈B↔a∈C:=by change (fun j=>actualPalmMarkedJointRegularization a (τ j))∈A↔(fun j=>actualPalmMarkedPathState a (τ j))∈A;rw [h']
    by_cases hb:a∈B
    · rw [Set.indicator_of_mem hb,Set.indicator_of_mem (hBC.mp hb),ha]
    · rw [Set.indicator_of_notMem hb,Set.indicator_of_notMem (fun hc=>hb (hBC.mpr hc))]
  rw [he]
  rcases ht.lt_or_eq with hlt|heq
  · exact actualPalmMarkedHistorySupExpectation ρ hρ hρ1 p hp n τ hτ t hlt A hA F hF
  · subst t
    rw [sub_self,actualPalmMarkedSupTimeNonneg p hp 0 le_rfl,actualPalmMarkedInfiniteSupZero,ContinuousLinearMap.one_apply]
    exact actualPalmMarkedHistorySupExpectationAtStart ρ hρ hρ1 p hp n τ hτ A hA F

#print axioms actualPalmMarkedHistorySupExpectationAtStart
#print axioms actualPalmMarkedHistoryRegularizedSupExpectation
end
end ASEPTwoPin
