import ASEPActualPalmTransitionKernel
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 6000000

theorem actualPalmSupObservableNonnegativeLIntegral (μ:Measure (Site→Bool)) [IsProbabilityMeasure μ]
    (F:actualPalmCylinderSupClosure) (hF:∀η,0≤(F.1 η).re):
    (∫⁻η,ENNReal.ofReal (F.1 η).re ∂μ)=ENNReal.ofReal (∫η,F.1 η ∂μ).re:=by
  have hIn:Integrable (fun η:Site→Bool=>F.1 η) μ:=Integrable.of_bound
    (actualPalmSupObservableMeasurable F).stronglyMeasurable.aestronglyMeasurable ‖F‖ (Eventually.of_forall fun η=>lp.norm_apply_le_norm (by simp) F.1 η)
  change (∫⁻η,ENNReal.ofReal (Complex.reCLM (F.1 η)) ∂μ)=ENNReal.ofReal (Complex.reCLM (∫η,F.1 η ∂μ))
  rw [←ofReal_integral_eq_lintegral_ofReal (Complex.reCLM.integrable_comp hIn) (Eventually.of_forall hF)]
  exact congrArg ENNReal.ofReal (Complex.reCLM.integral_comp_comm hIn)

theorem actualPalmTransitionChapmanKolmogorov (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (t u:ℝ) (ht:0≤t) (hu:0≤u) (η:Site→Bool):
    (actualPalmTransitionMeasure ρ hρ hρ1 p hp t ht η).bind (actualPalmTransitionMeasure ρ hρ hρ1 p hp u hu)=
      actualPalmTransitionMeasure ρ hρ hρ1 p hp (t+u) (add_nonneg ht hu) η:=by
  let K:=actualPalmTransitionMeasure ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure (K (t+u) (add_nonneg ht hu) η):=actualPalmTransitionMeasureProbability ρ hρ hρ1 p hp _ _ _
  haveI:IsProbabilityMeasure (K t ht η):=actualPalmTransitionMeasureProbability ρ hρ hρ1 p hp _ _ _
  symm
  apply actualPalmCylinderProbabilityMeasureExt
  intro s hs
  rw [Measure.bind_apply (actualPalmCylinderSetMeasurable hs) (actualPalmTransitionMeasureMeasurable ρ hρ hρ1 p hp u hu).aemeasurable]
  let F:=actualPalmCylinderIndicator s hs
  let U:=actualPalmInfiniteSupSemigroup ρ hρ hρ1 p hp u hu
  let T:=actualPalmInfiniteSupSemigroup ρ hρ hρ1 p hp t ht
  rw [actualPalmTransitionMeasureCylinder ρ hρ hρ1 p hp (t+u) (add_nonneg ht hu) η s hs]
  rw [lintegral_congr (fun ξ=>actualPalmTransitionMeasureCylinder ρ hρ hρ1 p hp u hu ξ s hs)]
  rw [actualPalmSupObservableNonnegativeLIntegral (K t ht η) (U F) (fun ξ=>actualPalmInfiniteSupPositive ρ hρ hρ1 p hp u hu F (by intro ζ;rw [actualPalmCylinderIndicatorApply];by_cases h:ζ∈s <;> simp [h]) ξ)]
  rw [actualPalmTransitionMeasureSupIntegral]
  rw [actualPalmInfiniteSupSemigroupAdd,ContinuousLinearMap.mul_apply]

theorem actualPalmTransitionStationaryBernoulli (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t):
    (actualPalmBernoulliMeasure ρ hρ hρ1).bind (actualPalmTransitionMeasure ρ hρ hρ1 p hp t ht)=actualPalmBernoulliMeasure ρ hρ hρ1:=by
  let μ:=actualPalmBernoulliMeasure ρ hρ hρ1
  let K:=actualPalmTransitionMeasure ρ hρ hρ1 p hp t ht
  haveI:IsProbabilityMeasure μ:=actualPalmBernoulliMeasureProbability ρ hρ hρ1
  symm
  apply actualPalmCylinderProbabilityMeasureExt
  intro s hs
  rw [Measure.bind_apply (actualPalmCylinderSetMeasurable hs) (actualPalmTransitionMeasureMeasurable ρ hρ hρ1 p hp t ht).aemeasurable]
  let F:=actualPalmCylinderIndicator s hs
  let T:=actualPalmInfiniteSupSemigroup ρ hρ hρ1 p hp t ht
  rw [lintegral_congr (fun ξ=>actualPalmTransitionMeasureCylinder ρ hρ hρ1 p hp t ht ξ s hs)]
  rw [actualPalmSupObservableNonnegativeLIntegral μ (T F) (fun ξ=>actualPalmInfiniteSupPositive ρ hρ hρ1 p hp t ht F (by intro ζ;rw [actualPalmCylinderIndicatorApply];by_cases h:ζ∈s <;> simp [h]) ξ)]
  rw [actualPalmBernoulliSemigroupInvariant,actualPalmSupObservableIntegral]
  rw [actualPalmBernoulliMeasureCylinder ρ hρ hρ1 s hs]
  unfold actualPalmCylinderSetMass;rw [dif_pos hs]

theorem actualPalmTransitionZeroDirac (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (η:Site→Bool):
    actualPalmTransitionMeasure ρ hρ hρ1 p hp 0 (by norm_num) η=Measure.dirac η:=by
  haveI:IsProbabilityMeasure (actualPalmTransitionMeasure ρ hρ hρ1 p hp 0 (by norm_num) η):=actualPalmTransitionMeasureProbability ρ hρ hρ1 p hp _ _ _
  apply actualPalmCylinderProbabilityMeasureExt
  intro s hs
  rw [actualPalmTransitionMeasureCylinder ρ hρ hρ1 p hp 0 (by norm_num) η s hs,actualPalmInfiniteSupSemigroupZero]
  change ENNReal.ofReal ((actualPalmCylinderIndicator s hs).1 η).re=_
  rw [actualPalmCylinderIndicatorApply,Measure.dirac_apply' _ (actualPalmCylinderSetMeasurable hs)]
  by_cases h:η∈s <;> simp [h,Set.indicator]

#print axioms actualPalmSupObservableNonnegativeLIntegral
#print axioms actualPalmTransitionChapmanKolmogorov
#print axioms actualPalmTransitionStationaryBernoulli
#print axioms actualPalmTransitionZeroDirac
end
end ASEPTwoPin
