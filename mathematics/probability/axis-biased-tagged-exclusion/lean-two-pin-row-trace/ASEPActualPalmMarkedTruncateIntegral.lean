import ASEPActualPalmPositiveFiniteMeasureIntegral
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 200000

theorem actualPalmMarkedSupIntegrable (p:Fin 4→ℝ) (hp:∀i,0≤p i) (t:ℝ) (ht:0≤t)
    (u:ActualPalmMarkedState) (F:actualPalmMarkedSupClosure):
    Integrable (fun z=>F.1 z) (actualPalmMarkedTransitionMeasure p hp t ht u):=by
  haveI:=actualPalmMarkedTransitionProbability p hp t ht u
  exact Integrable.of_bound (actualPalmMarkedSupObservableMeasurable F).stronglyMeasurable.aestronglyMeasurable ‖F.1‖
    (Eventually.of_forall (fun z=>lp.norm_apply_le_norm (by simp) F.1 z))

theorem actualPalmMarkedTruncateIntegral (p:Fin 4→ℝ) (hp:∀i,0≤p i) (t:ℝ) (ht:0≤t)
    (u:ActualPalmMarkedState) (F:actualPalmMarkedSupClosure) (C:Finset ActualPalmCountRegister):
    (∫z,(actualPalmMarkedTruncate C F).1 z ∂actualPalmMarkedTransitionMeasure p hp t ht u)=
      (actualPalmMarkedInfiniteSupSemigroup p hp t ht (actualPalmMarkedTruncate C F)).1 u:=by
  let μ:=actualPalmMarkedTransitionMeasure p hp t ht u
  let G:=actualPalmMarkedTruncate C F
  let m:=fun c:ActualPalmCountRegister=>actualPalmMarkedSliceMeasure p hp t ht u {c}
  let f:=fun c:ActualPalmCountRegister=>fun η:ActualPalmConfig=>(η,c)
  let ν:=fun c=>Measure.map (f c) (m c)
  have hI:Integrable (fun z=>G.1 z) (Measure.sum ν):=actualPalmMarkedSupIntegrable p hp t ht u G
  change (∫z,G.1 z ∂Measure.sum ν)=_
  rw [integral_sum_measure hI]
  have H:∀c:ActualPalmCountRegister,(∫z,G.1 z ∂ν c)=
      if c∈C then (actualPalmMarkedSliceFunctional p hp t ht u {c}) (actualPalmMarkedRestrict c F) else 0:=by
    intro c
    have hf:Measurable (f c):=measurable_id.prodMk measurable_const
    unfold ν
    rw [integral_map hf.aemeasurable (actualPalmMarkedSupObservableMeasurable G).stronglyMeasurable.aestronglyMeasurable]
    change (∫η,(actualPalmMarkedTruncate C F).1 (η,c) ∂m c)=_
    simp_rw [actualPalmMarkedTruncateApply]
    by_cases hc:c∈C
    · simp only [hc,if_true]
      unfold m actualPalmMarkedSliceMeasure
      exact actualPalmPositiveFiniteSupIntegral _ _ (actualPalmMarkedRestrict c F)
    · simp [hc]
  simp_rw [H]
  rw [tsum_eq_sum (s:=C) (fun c hc=>if_neg hc)]
  simp_rw [Finset.sum_ite_mem]
  have he:∀c,(actualPalmMarkedSliceFunctional p hp t ht u {c}) (actualPalmMarkedRestrict c F)=
      (actualPalmMarkedInfiniteSupSemigroup p hp t ht (actualPalmMarkedSlice {c} (actualPalmMarkedRestrict c F))).1 u:=fun _=>rfl
  simp_rw [he]
  unfold actualPalmMarkedTruncate
  rw [map_sum,Submodule.coe_sum,lp.coeFn_sum,Finset.sum_apply]
  rw [Finset.inter_self]

#print axioms actualPalmMarkedSupIntegrable
#print axioms actualPalmMarkedTruncateIntegral
end
end ASEPTwoPin
