import ASEPFiniteRangeMarkedHistorySupExpectation
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem asepFiniteRangeMarkedHistorySupExpectationAtStart (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (n:ℕ) (τ:Fin (n+1)→NNReal) (hτ:StrictMono τ)
    (A:Set (Fin (n+1)→(ASEPFiniteRangeMarkedState D))) (hA:MeasurableSet A) (F:asepFiniteRangeMarkedSupClosure D):
    (∫a in (fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>fun j=>asepFiniteRangeMarkedPathState D a (τ j)) ⁻¹' A,
      (F.1 (asepFiniteRangeMarkedPathState D a (τ (Fin.last n)))).re ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)=
    ∫h in A,(F.1 (h (Fin.last n))).re ∂asepFiniteRangeMarkedFiniteGridLaw D ρ hρ hρ1 p hp n τ hτ.monotone:=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  let ν:=asepFiniteRangeMarkedFiniteGridLaw D ρ hρ hρ1 p hp n τ hτ.monotone
  let r:=fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>fun j=>asepFiniteRangeMarkedPathState D a (τ j)
  let G:=fun h:Fin (n+1)→(ASEPFiniteRangeMarkedState D)=>(F.1 (h (Fin.last n))).re
  have hr:Measurable r:=measurable_pi_lambda _ fun _=>asepFiniteRangeMarkedPathStateMeasurable D _
  have hG:Measurable G:=Complex.continuous_re.measurable.comp ((asepFiniteRangeMarkedSupObservableMeasurable D F).comp (measurable_pi_apply _))
  change (∫a in r ⁻¹' A,G (r a) ∂μ)=∫h in A,G h ∂ν
  rw [←integral_indicator (hA.preimage hr),←integral_indicator hA]
  have he:(r ⁻¹' A).indicator (fun a=>G (r a))=(fun a=>A.indicator G (r a)):=by
    funext a
    by_cases h:r a∈A <;> simp [h]
  rw [he,←integral_map hr.aemeasurable (hG.indicator hA).stronglyMeasurable.aestronglyMeasurable]
  exact congrArg (fun ν=>∫h,A.indicator G h ∂ν) (asepFiniteRangeMarkedRealTimeOrderedGrid D ρ hρ hρ1 p hp n τ hτ)

theorem asepFiniteRangeMarkedHistoryRegularizedSupExpectation (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
(n:ℕ) (τ:Fin (n+1)→NNReal) (hτ:StrictMono τ) (t:NNReal) (ht:τ (Fin.last n)≤t)
    (A:Set (Fin (n+1)→(ASEPFiniteRangeMarkedState D))) (hA:MeasurableSet A)
    (F:asepFiniteRangeMarkedSupClosure D) (hF:∀u,0≤(F.1 u).re):
    (∫a in (fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>fun j=>asepFiniteRangeMarkedJointRegularization D a (τ j)) ⁻¹' A,
      (F.1 (asepFiniteRangeMarkedJointRegularization D a t)).re ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)=
    ∫h in A,((asepFiniteRangeMarkedSupTime D p hp ((t:ℝ)-(τ (Fin.last n):ℝ)) F).1 (h (Fin.last n))).re
      ∂asepFiniteRangeMarkedFiniteGridLaw D ρ hρ hρ1 p hp n τ hτ.monotone:=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  let B:=(fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>fun j=>asepFiniteRangeMarkedJointRegularization D a (τ j)) ⁻¹' A
  let C:=(fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>fun j=>asepFiniteRangeMarkedPathState D a (τ j)) ⁻¹' A
  have hB:MeasurableSet B:=hA.preimage (measurable_pi_lambda _ fun _=>asepFiniteRangeMarkedJointRegularizationMeasurable D _)
  have hC:MeasurableSet C:=hA.preimage (measurable_pi_lambda _ fun _=>asepFiniteRangeMarkedPathStateMeasurable D _)
  have he:(∫a in B,(F.1 (asepFiniteRangeMarkedJointRegularization D a t)).re ∂μ)=
      ∫a in C,(F.1 (asepFiniteRangeMarkedPathState D a t)).re ∂μ:=by
    rw [←integral_indicator hB,←integral_indicator hC]
    apply integral_congr_ae
    have H:∀ᵐa∂μ,∀j,asepFiniteRangeMarkedJointRegularization D a (τ j)=asepFiniteRangeMarkedPathState D a (τ j):=by
      rw [ae_all_iff]
      exact fun j=>asepFiniteRangeMarkedJointModification D ρ hρ hρ1 p hp _
    filter_upwards [H,asepFiniteRangeMarkedJointModification D ρ hρ hρ1 p hp t] with a h ha
    have h':(fun j=>asepFiniteRangeMarkedJointRegularization D a (τ j))=(fun j=>asepFiniteRangeMarkedPathState D a (τ j)):=funext h
    have hBC:a∈B↔a∈C:=by change (fun j=>asepFiniteRangeMarkedJointRegularization D a (τ j))∈A↔(fun j=>asepFiniteRangeMarkedPathState D a (τ j))∈A;rw [h']
    by_cases hb:a∈B
    · rw [Set.indicator_of_mem hb,Set.indicator_of_mem (hBC.mp hb),ha]
    · rw [Set.indicator_of_notMem hb,Set.indicator_of_notMem (fun hc=>hb (hBC.mpr hc))]
  rw [he]
  rcases ht.lt_or_eq with hlt|heq
  · exact asepFiniteRangeMarkedHistorySupExpectation D ρ hρ hρ1 p hp n τ hτ t hlt A hA F hF
  · subst t
    rw [sub_self,asepFiniteRangeMarkedSupTimeNonneg D p hp 0 le_rfl,asepFiniteRangeMarkedInfiniteSupZero D,ContinuousLinearMap.one_apply]
    exact asepFiniteRangeMarkedHistorySupExpectationAtStart D ρ hρ hρ1 p hp n τ hτ A hA F

#print axioms asepFiniteRangeMarkedHistorySupExpectationAtStart
#print axioms asepFiniteRangeMarkedHistoryRegularizedSupExpectation
end
end ASEPTwoPin
