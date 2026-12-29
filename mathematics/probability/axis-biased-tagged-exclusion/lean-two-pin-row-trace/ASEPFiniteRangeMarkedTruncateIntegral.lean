import ASEPActualPalmPositiveFiniteMeasureIntegral
import ASEPFiniteRangeMarkedSliceRestriction
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 200000

theorem asepFiniteRangeMarkedSupIntegrable (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (t:ℝ) (ht:0≤t)
    (u:ASEPFiniteRangeMarkedState D) (F:(asepFiniteRangeMarkedSupClosure D)):
    Integrable (fun z=>F.1 z) (asepFiniteRangeMarkedTransitionMeasure D p hp t ht u):=by
  haveI:=asepFiniteRangeMarkedTransitionProbability D p hp t ht u
  exact Integrable.of_bound (asepFiniteRangeMarkedSupObservableMeasurable D F).stronglyMeasurable.aestronglyMeasurable ‖F.1‖
    (Eventually.of_forall (fun z=>lp.norm_apply_le_norm (by simp) F.1 z))

theorem asepFiniteRangeMarkedTruncateIntegral (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (t:ℝ) (ht:0≤t)
    (u:ASEPFiniteRangeMarkedState D) (F:(asepFiniteRangeMarkedSupClosure D)) (C:Finset (ASEPFiniteRangeCountRegister D)):
    (∫z,(asepFiniteRangeMarkedTruncate D C F).1 z ∂asepFiniteRangeMarkedTransitionMeasure D p hp t ht u)=
      (asepFiniteRangeMarkedInfiniteSupSemigroup D p hp t ht (asepFiniteRangeMarkedTruncate D C F)).1 u:=by
  let μ:=asepFiniteRangeMarkedTransitionMeasure D p hp t ht u
  let G:=asepFiniteRangeMarkedTruncate D C F
  let m:=fun c:ASEPFiniteRangeCountRegister D=>asepFiniteRangeMarkedSliceMeasure D p hp t ht u {c}
  let f:=fun c:ASEPFiniteRangeCountRegister D=>fun η:ActualPalmConfig=>(η,c)
  let ν:=fun c=>Measure.map (f c) (m c)
  have hI:Integrable (fun z=>G.1 z) (Measure.sum ν):=asepFiniteRangeMarkedSupIntegrable D p hp t ht u G
  change (∫z,G.1 z ∂Measure.sum ν)=_
  rw [integral_sum_measure hI]
  have H:∀c:ASEPFiniteRangeCountRegister D,(∫z,G.1 z ∂ν c)=
      if c∈C then (asepFiniteRangeMarkedSliceFunctional D p hp t ht u {c}) (asepFiniteRangeMarkedRestrict D c F) else 0:=by
    intro c
    have hf:Measurable (f c):=measurable_id.prodMk measurable_const
    unfold ν
    rw [integral_map hf.aemeasurable (asepFiniteRangeMarkedSupObservableMeasurable D G).stronglyMeasurable.aestronglyMeasurable]
    change (∫η,(asepFiniteRangeMarkedTruncate D C F).1 (η,c) ∂m c)=_
    simp_rw [asepFiniteRangeMarkedTruncateApply]
    by_cases hc:c∈C
    · simp only [hc,if_true]
      unfold m asepFiniteRangeMarkedSliceMeasure
      exact actualPalmPositiveFiniteSupIntegral _ _ (asepFiniteRangeMarkedRestrict D c F)
    · simp [hc]
  simp_rw [H]
  rw [tsum_eq_sum (s:=C) (fun c hc=>if_neg hc)]
  simp_rw [Finset.sum_ite_mem]
  have he:∀c,(asepFiniteRangeMarkedSliceFunctional D p hp t ht u {c}) (asepFiniteRangeMarkedRestrict D c F)=
      (asepFiniteRangeMarkedInfiniteSupSemigroup D p hp t ht (asepFiniteRangeMarkedSlice D {c} (asepFiniteRangeMarkedRestrict D c F))).1 u:=fun _=>rfl
  simp_rw [he]
  unfold asepFiniteRangeMarkedTruncate
  rw [map_sum,Submodule.coe_sum,lp.coeFn_sum,Finset.sum_apply]
  rw [Finset.inter_self]

#print axioms asepFiniteRangeMarkedSupIntegrable
#print axioms asepFiniteRangeMarkedTruncateIntegral
end
end ASEPTwoPin
