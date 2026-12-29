import ASEPActualPalmMarkedTransitionKernel
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 6000000

theorem actualPalmMarkedSupObservableNonnegativeLIntegral (μ:Measure ActualPalmMarkedState) [IsProbabilityMeasure μ]
    (F:actualPalmMarkedSupClosure) (hF:∀η,0≤(F.1 η).re):
    (∫⁻η,ENNReal.ofReal (F.1 η).re ∂μ)=ENNReal.ofReal (∫η,F.1 η ∂μ).re:=by
  have hIn:Integrable (fun η:ActualPalmMarkedState=>F.1 η) μ:=Integrable.of_bound
    (actualPalmMarkedSupObservableMeasurable F).stronglyMeasurable.aestronglyMeasurable ‖F‖ (Eventually.of_forall fun η=>lp.norm_apply_le_norm (by simp) F.1 η)
  change (∫⁻η,ENNReal.ofReal (Complex.reCLM (F.1 η)) ∂μ)=ENNReal.ofReal (Complex.reCLM (∫η,F.1 η ∂μ))
  rw [←ofReal_integral_eq_lintegral_ofReal (Complex.reCLM.integrable_comp hIn) (Eventually.of_forall hF)]
  exact congrArg ENNReal.ofReal (Complex.reCLM.integral_comp_comm hIn)

theorem actualPalmMarkedTransitionChapmanKolmogorov (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (t u:ℝ) (ht:0≤t) (hu:0≤u) (η:ActualPalmMarkedState):
    (actualPalmMarkedTransitionMeasure p hp t ht η).bind (actualPalmMarkedTransitionMeasure p hp u hu)=
      actualPalmMarkedTransitionMeasure p hp (t+u) (add_nonneg ht hu) η:=by
  let K:=actualPalmMarkedTransitionMeasure p hp
  haveI:IsProbabilityMeasure (K (t+u) (add_nonneg ht hu) η):=actualPalmMarkedTransitionProbability p hp _ _ _
  haveI:IsProbabilityMeasure (K t ht η):=actualPalmMarkedTransitionProbability p hp _ _ _
  symm
  apply actualPalmMarkedCylinderProbabilityMeasureExt
  intro s hs
  rw [Measure.bind_apply (actualPalmMarkedCylinderSetMeasurable s hs) (actualPalmMarkedTransitionMeasureMeasurable p hp u hu).aemeasurable]
  let F:=actualPalmMarkedSetIndicator s hs
  let U:=actualPalmMarkedInfiniteSupSemigroup p hp u hu
  let T:=actualPalmMarkedInfiniteSupSemigroup p hp t ht
  rw [actualPalmMarkedTransitionCylinder p hp (t+u) (add_nonneg ht hu) η s hs]
  rw [lintegral_congr (fun ξ=>actualPalmMarkedTransitionCylinder p hp u hu ξ s hs)]
  rw [actualPalmMarkedSupObservableNonnegativeLIntegral (K t ht η) (U F) (fun ξ=>actualPalmMarkedInfinitePositive p hp u hu F (by intro ζ;rw [actualPalmMarkedSetIndicatorApply];by_cases h:ζ∈s <;> simp [h]) ξ)]
  rw [actualPalmMarkedTransitionSupIntegral]
  rw [actualPalmMarkedInfiniteSupSemigroupAdd,ContinuousLinearMap.mul_apply]

#print axioms actualPalmMarkedSupObservableNonnegativeLIntegral
#print axioms actualPalmMarkedTransitionChapmanKolmogorov
end
end ASEPTwoPin
