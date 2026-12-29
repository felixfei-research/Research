import ASEPFiniteRangeMarkedEnvironmentDynkinIntegral
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem asepFiniteRangeMarkedRegularizedSupRealIntegrable (D:Finset Site) (μ:Measure (ASEPFiniteRangeMarkedRealTimePath D)) [IsFiniteMeasure μ]
    (F:(asepFiniteRangeMarkedSupClosure D)) (t:NNReal):
    Integrable (fun a=>(F.1 (asepFiniteRangeMarkedJointRegularization D a t)).re) μ:=
  Integrable.of_bound (Complex.continuous_re.measurable.comp ((asepFiniteRangeMarkedSupObservableMeasurable D F).comp
    (asepFiniteRangeMarkedJointRegularizationMeasurable D t))).stronglyMeasurable.aestronglyMeasurable ‖F‖
    (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs];exact (Complex.abs_re_le_norm _).trans (lp.norm_apply_le_norm (by simp) F.1 _))

theorem asepFiniteRangeMarkedHistoryRegularizedSignedExpectation (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
     (n:ℕ) (τ:Fin (n+1)→NNReal) (hτ:StrictMono τ) (t:NNReal) (ht:τ (Fin.last n)≤t)
    (A:Set (Fin (n+1)→(ASEPFiniteRangeMarkedState D))) (hA:MeasurableSet A) (F:(asepFiniteRangeMarkedSupClosure D)):
    (∫a in (fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>fun j=>asepFiniteRangeMarkedJointRegularization D a (τ j)) ⁻¹' A,
      (F.1 (asepFiniteRangeMarkedJointRegularization D a t)).re ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)=
    ∫h in A,((asepFiniteRangeMarkedSupTime D p hp ((t:ℝ)-(τ (Fin.last n):ℝ)) F).1 (h (Fin.last n))).re
      ∂asepFiniteRangeMarkedFiniteGridLaw D ρ hρ hρ1 p hp n τ hτ.monotone:=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  let ν:=asepFiniteRangeMarkedFiniteGridLaw D ρ hρ hρ1 p hp n τ hτ.monotone
  let B:=(fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>fun j=>asepFiniteRangeMarkedJointRegularization D a (τ j)) ⁻¹' A
  let d:ℝ:=(t:ℝ)-(τ (Fin.last n):ℝ)
  have hd:0≤d:=sub_nonneg.mpr (by exact_mod_cast ht)
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure ν:=asepFiniteRangeMarkedFiniteGridProbability D ρ hρ hρ1 p hp n τ hτ.monotone
  let C:=asepFiniteRangeMarkedConst D (‖F‖:ℂ)
  have hC:∀u:(ASEPFiniteRangeMarkedState D),0≤(C.1 u).re:=by intro u;change 0≤‖F‖;exact norm_nonneg _
  have hFC:∀u:(ASEPFiniteRangeMarkedState D),0≤((F+C).1 u).re:=by
    intro u;change 0≤(F.1 u+(‖F‖:ℂ)).re
    rw [Complex.add_re,Complex.ofReal_re]
    have H:|(F.1 u).re|≤‖F‖:=(Complex.abs_re_le_norm _).trans (lp.norm_apply_le_norm (by simp) F.1 _)
    linarith [neg_abs_le (F.1 u).re]
  have H:=asepFiniteRangeMarkedHistoryRegularizedSupExpectation D ρ hρ hρ1 p hp n τ hτ t ht A hA (F+C) hFC
  have Hc:=asepFiniteRangeMarkedHistoryRegularizedSupExpectation D ρ hρ hρ1 p hp n τ hτ t ht A hA C hC
  have hI:∀Q:(asepFiniteRangeMarkedSupClosure D),Integrable (fun h:Fin (n+1)→(ASEPFiniteRangeMarkedState D)=>(Q.1 (h (Fin.last n))).re) (ν.restrict A):=by
    intro Q
    exact Integrable.of_bound (Complex.continuous_re.measurable.comp ((asepFiniteRangeMarkedSupObservableMeasurable D Q).comp (measurable_pi_apply (Fin.last n)))).stronglyMeasurable.aestronglyMeasurable ‖Q‖
      (Eventually.of_forall fun h=>by rw [Real.norm_eq_abs];exact (Complex.abs_re_le_norm _).trans (lp.norm_apply_le_norm (by simp) Q.1 _))
  change (∫a in B,((F+C).1 (asepFiniteRangeMarkedJointRegularization D a t)).re ∂μ)=
    ∫h in A,((asepFiniteRangeMarkedSupTime D p hp d (F+C)).1 (h (Fin.last n))).re ∂ν at H
  change (∫a in B,(C.1 (asepFiniteRangeMarkedJointRegularization D a t)).re ∂μ)=
    ∫h in A,((asepFiniteRangeMarkedSupTime D p hp d C).1 (h (Fin.last n))).re ∂ν at Hc
  rw [map_add] at H
  change (∫a in B,(F.1 (asepFiniteRangeMarkedJointRegularization D a t)+C.1 (asepFiniteRangeMarkedJointRegularization D a t)).re ∂μ)=
    ∫h in A,((asepFiniteRangeMarkedSupTime D p hp d F).1 (h (Fin.last n))+(asepFiniteRangeMarkedSupTime D p hp d C).1 (h (Fin.last n))).re ∂ν at H
  simp_rw [Complex.add_re] at H
  rw [integral_add (asepFiniteRangeMarkedRegularizedSupRealIntegrable D (μ.restrict B) F t) (asepFiniteRangeMarkedRegularizedSupRealIntegrable D (μ.restrict B) C t),
    integral_add (hI _) (hI _)] at H
  change (∫a in B,(F.1 (asepFiniteRangeMarkedJointRegularization D a t)).re ∂μ)=
    ∫h in A,((asepFiniteRangeMarkedSupTime D p hp d F).1 (h (Fin.last n))).re ∂ν
  linarith

#print axioms asepFiniteRangeMarkedRegularizedSupRealIntegrable
#print axioms asepFiniteRangeMarkedHistoryRegularizedSignedExpectation
end
end ASEPTwoPin
