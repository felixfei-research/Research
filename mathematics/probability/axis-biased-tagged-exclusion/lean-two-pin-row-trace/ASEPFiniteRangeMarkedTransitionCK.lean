import ASEPFiniteRangeMarkedTransitionKernel
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 6000000

theorem asepFiniteRangeMarkedSupObservableNonnegativeLIntegral (D:Finset Site) (μ:Measure (ASEPFiniteRangeMarkedState D)) [IsProbabilityMeasure μ]
    (F:(asepFiniteRangeMarkedSupClosure D)) (hF:∀η,0≤(F.1 η).re):
    (∫⁻η,ENNReal.ofReal (F.1 η).re ∂μ)=ENNReal.ofReal (∫η,F.1 η ∂μ).re:=by
  have hIn:Integrable (fun η:ASEPFiniteRangeMarkedState D=>F.1 η) μ:=Integrable.of_bound
    (asepFiniteRangeMarkedSupObservableMeasurable D F).stronglyMeasurable.aestronglyMeasurable ‖F‖ (Eventually.of_forall fun η=>lp.norm_apply_le_norm (by simp) F.1 η)
  change (∫⁻η,ENNReal.ofReal (Complex.reCLM (F.1 η)) ∂μ)=ENNReal.ofReal (Complex.reCLM (∫η,F.1 η ∂μ))
  rw [←ofReal_integral_eq_lintegral_ofReal (Complex.reCLM.integrable_comp hIn) (Eventually.of_forall hF)]
  exact congrArg ENNReal.ofReal (Complex.reCLM.integral_comp_comm hIn)

theorem asepFiniteRangeMarkedTransitionChapmanKolmogorov (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i)
    (t u:ℝ) (ht:0≤t) (hu:0≤u) (η:ASEPFiniteRangeMarkedState D):
    (asepFiniteRangeMarkedTransitionMeasure D p hp t ht η).bind (asepFiniteRangeMarkedTransitionMeasure D p hp u hu)=
      asepFiniteRangeMarkedTransitionMeasure D p hp (t+u) (add_nonneg ht hu) η:=by
  let K:=asepFiniteRangeMarkedTransitionMeasure D p hp
  haveI:IsProbabilityMeasure (K (t+u) (add_nonneg ht hu) η):=asepFiniteRangeMarkedTransitionProbability D p hp _ _ _
  haveI:IsProbabilityMeasure (K t ht η):=asepFiniteRangeMarkedTransitionProbability D p hp _ _ _
  symm
  apply asepFiniteRangeMarkedCylinderProbabilityMeasureExt D
  intro s hs
  rw [Measure.bind_apply (asepFiniteRangeMarkedCylinderSetMeasurable D s hs) (asepFiniteRangeMarkedTransitionMeasureMeasurable D p hp u hu).aemeasurable]
  let F:=asepFiniteRangeMarkedSetIndicator D s hs
  let U:=asepFiniteRangeMarkedInfiniteSupSemigroup D p hp u hu
  let T:=asepFiniteRangeMarkedInfiniteSupSemigroup D p hp t ht
  rw [asepFiniteRangeMarkedTransitionCylinder D p hp (t+u) (add_nonneg ht hu) η s hs]
  rw [lintegral_congr (fun ξ=>asepFiniteRangeMarkedTransitionCylinder D p hp u hu ξ s hs)]
  rw [asepFiniteRangeMarkedSupObservableNonnegativeLIntegral D (K t ht η) (U F) (fun ξ=>asepFiniteRangeMarkedInfinitePositive D p hp u hu F (by intro ζ;rw [asepFiniteRangeMarkedSetIndicatorApply];by_cases h:ζ∈s <;> simp [h]) ξ)]
  rw [asepFiniteRangeMarkedTransitionSupIntegral]
  rw [asepFiniteRangeMarkedInfiniteSupSemigroupAdd,ContinuousLinearMap.mul_apply]

#print axioms asepFiniteRangeMarkedSupObservableNonnegativeLIntegral
#print axioms asepFiniteRangeMarkedTransitionChapmanKolmogorov
end
end ASEPTwoPin
