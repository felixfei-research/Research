import ASEPActualPalmMarkedEnvironmentDynkinIntegral
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmMarkedRegularizedSupRealIntegrable (μ:Measure ActualPalmMarkedRealTimePath) [IsFiniteMeasure μ]
    (F:actualPalmMarkedSupClosure) (t:NNReal):
    Integrable (fun a=>(F.1 (actualPalmMarkedJointRegularization a t)).re) μ:=
  Integrable.of_bound (Complex.continuous_re.measurable.comp ((actualPalmMarkedSupObservableMeasurable F).comp
    (actualPalmMarkedJointRegularizationMeasurable t))).stronglyMeasurable.aestronglyMeasurable ‖F‖
    (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs];exact (Complex.abs_re_le_norm _).trans (lp.norm_apply_le_norm (by simp) F.1 _))

theorem actualPalmMarkedHistoryRegularizedSignedExpectation (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (n:ℕ) (τ:Fin (n+1)→NNReal) (hτ:StrictMono τ) (t:NNReal) (ht:τ (Fin.last n)≤t)
    (A:Set (Fin (n+1)→ActualPalmMarkedState)) (hA:MeasurableSet A) (F:actualPalmMarkedSupClosure):
    (∫a in (fun a:ActualPalmMarkedRealTimePath=>fun j=>actualPalmMarkedJointRegularization a (τ j)) ⁻¹' A,
      (F.1 (actualPalmMarkedJointRegularization a t)).re ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)=
    ∫h in A,((actualPalmMarkedSupTime p hp ((t:ℝ)-(τ (Fin.last n):ℝ)) F).1 (h (Fin.last n))).re
      ∂actualPalmMarkedFiniteGridLaw ρ hρ hρ1 p hp n τ hτ.monotone:=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  let ν:=actualPalmMarkedFiniteGridLaw ρ hρ hρ1 p hp n τ hτ.monotone
  let B:=(fun a:ActualPalmMarkedRealTimePath=>fun j=>actualPalmMarkedJointRegularization a (τ j)) ⁻¹' A
  let d:ℝ:=(t:ℝ)-(τ (Fin.last n):ℝ)
  have hd:0≤d:=sub_nonneg.mpr (by exact_mod_cast ht)
  haveI:IsProbabilityMeasure μ:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure ν:=actualPalmMarkedFiniteGridProbability ρ hρ hρ1 p hp n τ hτ.monotone
  let C:=actualPalmMarkedConst (‖F‖:ℂ)
  have hC:∀u:ActualPalmMarkedState,0≤(C.1 u).re:=by intro u;change 0≤‖F‖;exact norm_nonneg _
  have hFC:∀u:ActualPalmMarkedState,0≤((F+C).1 u).re:=by
    intro u;change 0≤(F.1 u+(‖F‖:ℂ)).re
    rw [Complex.add_re,Complex.ofReal_re]
    have H:|(F.1 u).re|≤‖F‖:=(Complex.abs_re_le_norm _).trans (lp.norm_apply_le_norm (by simp) F.1 _)
    linarith [neg_abs_le (F.1 u).re]
  have H:=actualPalmMarkedHistoryRegularizedSupExpectation ρ hρ hρ1 p hp hpos n τ hτ t ht A hA (F+C) hFC
  have Hc:=actualPalmMarkedHistoryRegularizedSupExpectation ρ hρ hρ1 p hp hpos n τ hτ t ht A hA C hC
  have hI:∀Q:actualPalmMarkedSupClosure,Integrable (fun h:Fin (n+1)→ActualPalmMarkedState=>(Q.1 (h (Fin.last n))).re) (ν.restrict A):=by
    intro Q
    exact Integrable.of_bound (Complex.continuous_re.measurable.comp ((actualPalmMarkedSupObservableMeasurable Q).comp (measurable_pi_apply _))).stronglyMeasurable.aestronglyMeasurable ‖Q‖
      (Eventually.of_forall fun h=>by rw [Real.norm_eq_abs];exact (Complex.abs_re_le_norm _).trans (lp.norm_apply_le_norm (by simp) Q.1 _))
  change (∫a in B,((F+C).1 (actualPalmMarkedJointRegularization a t)).re ∂μ)=
    ∫h in A,((actualPalmMarkedSupTime p hp d (F+C)).1 (h (Fin.last n))).re ∂ν at H
  change (∫a in B,(C.1 (actualPalmMarkedJointRegularization a t)).re ∂μ)=
    ∫h in A,((actualPalmMarkedSupTime p hp d C).1 (h (Fin.last n))).re ∂ν at Hc
  rw [map_add] at H
  change (∫a in B,(F.1 (actualPalmMarkedJointRegularization a t)+C.1 (actualPalmMarkedJointRegularization a t)).re ∂μ)=
    ∫h in A,((actualPalmMarkedSupTime p hp d F).1 (h (Fin.last n))+(actualPalmMarkedSupTime p hp d C).1 (h (Fin.last n))).re ∂ν at H
  simp_rw [Complex.add_re] at H
  rw [integral_add (actualPalmMarkedRegularizedSupRealIntegrable (μ.restrict B) F t) (actualPalmMarkedRegularizedSupRealIntegrable (μ.restrict B) C t),
    integral_add (hI _) (hI _)] at H
  change (∫a in B,(F.1 (actualPalmMarkedJointRegularization a t)).re ∂μ)=
    ∫h in A,((actualPalmMarkedSupTime p hp d F).1 (h (Fin.last n))).re ∂ν
  linarith

#print axioms actualPalmMarkedRegularizedSupRealIntegrable
#print axioms actualPalmMarkedHistoryRegularizedSignedExpectation
end
end ASEPTwoPin
