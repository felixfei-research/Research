import ASEPActualPalmMarkedTransitionSupIntegral
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 200000

def ActualPalmMarkedCylinderSet (A:Set ActualPalmMarkedState):Prop:=
  ∃V:Finset Site,∀η ξ:ActualPalmConfig,∀c:ActualPalmCountRegister,(∀x∈V,η x=ξ x)→((η,c)∈A↔(ξ,c)∈A)

def actualPalmMarkedSetIndicator (A:Set ActualPalmMarkedState) (hA:ActualPalmMarkedCylinderSet A):actualPalmMarkedSupClosure:=
  ⟨actualPalmMarkedBoundedOf (fun z=>if z∈A then 1 else 0) 1 (fun z=>by change ‖(if z∈A then (1:ℂ) else 0)‖≤1;split_ifs <;> simp),
    actualPalmMarkedSubmodule.le_topologicalClosure (by
      obtain ⟨V,hV⟩:=hA
      refine ⟨V,fun η ξ c h=>?_⟩
      change (if (η,c)∈A then (1:ℂ) else 0)=(if (ξ,c)∈A then 1 else 0)
      rw [hV η ξ c h])⟩

theorem actualPalmMarkedSetIndicatorApply (A:Set ActualPalmMarkedState) (hA:ActualPalmMarkedCylinderSet A) (z:ActualPalmMarkedState):
    (actualPalmMarkedSetIndicator A hA).1 z=if z∈A then 1 else 0:=rfl

theorem actualPalmMarkedCylinderSetMeasurable (A:Set ActualPalmMarkedState) (hA:ActualPalmMarkedCylinderSet A):
    MeasurableSet A:=by
  have hm:=actualPalmMarkedSupObservableMeasurable (actualPalmMarkedSetIndicator A hA)
  have he:A=(fun z=>(actualPalmMarkedSetIndicator A hA).1 z) ⁻¹' {(1:ℂ)}:=by
    ext z
    rw [Set.mem_preimage,actualPalmMarkedSetIndicatorApply]
    by_cases h:z∈A <;> simp [h]
  rw [he]
  exact hm (measurableSet_singleton _)

theorem actualPalmMarkedCylinderGenerate:
    (inferInstance:MeasurableSpace ActualPalmMarkedState)=MeasurableSpace.generateFrom {s|ActualPalmMarkedCylinderSet s}:=by
  apply le_antisymm
  · change MeasurableSpace.comap Prod.fst (inferInstance:MeasurableSpace ActualPalmConfig)⊔
      MeasurableSpace.comap Prod.snd (inferInstance:MeasurableSpace ActualPalmCountRegister)≤_
    apply sup_le
    · rw [actualPalmCylinderGenerate,MeasurableSpace.comap_generateFrom]
      apply MeasurableSpace.generateFrom_le
      intro A hA
      obtain ⟨B,hB,rfl⟩:=hA
      apply MeasurableSpace.measurableSet_generateFrom
      obtain ⟨V,hV⟩:=hB
      exact ⟨V,fun η ξ c h=>hV η ξ h⟩
    · intro A hA
      obtain ⟨B,hB,rfl⟩:=MeasurableSpace.measurableSet_comap.mp hA
      apply MeasurableSpace.measurableSet_generateFrom
      exact ⟨∅,fun _ _ _ _=>Iff.rfl⟩
  · exact MeasurableSpace.generateFrom_le actualPalmMarkedCylinderSetMeasurable

theorem actualPalmMarkedCylinderPiSystem:IsPiSystem {s:Set ActualPalmMarkedState|ActualPalmMarkedCylinderSet s}:=by
  intro s hs t ht _
  obtain ⟨V,hV⟩:=hs
  obtain ⟨W,hW⟩:=ht
  refine ⟨V∪W,?_⟩
  intro η ξ c h
  simp only [Set.mem_inter_iff,hV η ξ c (fun x hx=>h x (Finset.mem_union_left _ hx)),
    hW η ξ c (fun x hx=>h x (Finset.mem_union_right _ hx))]

theorem actualPalmMarkedTransitionCylinder (p:Fin 4→ℝ) (hp:∀i,0≤p i) (t:ℝ) (ht:0≤t)
    (u:ActualPalmMarkedState) (A:Set ActualPalmMarkedState) (hA:ActualPalmMarkedCylinderSet A):
    actualPalmMarkedTransitionMeasure p hp t ht u A=
      ENNReal.ofReal ((actualPalmMarkedInfiniteSupSemigroup p hp t ht (actualPalmMarkedSetIndicator A hA)).1 u).re:=by
  let μ:=actualPalmMarkedTransitionMeasure p hp t ht u
  haveI:IsProbabilityMeasure μ:=actualPalmMarkedTransitionProbability p hp t ht u
  have H:=actualPalmMarkedTransitionSupIntegral p hp t ht u (actualPalmMarkedSetIndicator A hA)
  have he:(fun z=>(actualPalmMarkedSetIndicator A hA).1 z)=A.indicator (fun _=>(1:ℂ)):=by
    funext z;rw [actualPalmMarkedSetIndicatorApply];by_cases h:z∈A <;> simp [Set.indicator,h]
  rw [he,integral_indicator (actualPalmMarkedCylinderSetMeasurable A hA),integral_const,Measure.real,
    Measure.restrict_apply MeasurableSet.univ,Set.univ_inter] at H
  change (ENNReal.toReal (μ A):ℝ) • (1:ℂ)=_ at H
  rw [Complex.real_smul,mul_one] at H
  have h:=congrArg Complex.re H
  rw [Complex.ofReal_re] at h
  rw [←h,ENNReal.ofReal_toReal (measure_ne_top μ A)]

#print axioms actualPalmMarkedSetIndicatorApply
#print axioms actualPalmMarkedCylinderSetMeasurable
#print axioms actualPalmMarkedCylinderGenerate
#print axioms actualPalmMarkedCylinderPiSystem
#print axioms actualPalmMarkedTransitionCylinder
end
end ASEPTwoPin
