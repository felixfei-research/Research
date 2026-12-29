import ASEPFiniteRangeMarkedTransitionSupIntegral
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 200000

def ASEPFiniteRangeMarkedCylinderSet (D:Finset Site) (A:Set (ASEPFiniteRangeMarkedState D)):Prop:=
  ∃V:Finset Site,∀η ξ:ActualPalmConfig,∀c:ASEPFiniteRangeCountRegister D,(∀x∈V,η x=ξ x)→((η,c)∈A↔(ξ,c)∈A)

def asepFiniteRangeMarkedSetIndicator (D:Finset Site) (A:Set (ASEPFiniteRangeMarkedState D)) (hA:ASEPFiniteRangeMarkedCylinderSet D A):(asepFiniteRangeMarkedSupClosure D):=
  ⟨asepFiniteRangeMarkedBoundedOf D (fun z=>if z∈A then 1 else 0) 1 (fun z=>by change ‖(if z∈A then (1:ℂ) else 0)‖≤1;split_ifs <;> simp),
    (asepFiniteRangeMarkedSubmodule D).le_topologicalClosure (by
      obtain ⟨V,hV⟩:=hA
      refine ⟨V,fun η ξ c h=>?_⟩
      change (if (η,c)∈A then (1:ℂ) else 0)=(if (ξ,c)∈A then 1 else 0)
      rw [hV η ξ c h])⟩

theorem asepFiniteRangeMarkedSetIndicatorApply (D:Finset Site) (A:Set (ASEPFiniteRangeMarkedState D)) (hA:ASEPFiniteRangeMarkedCylinderSet D A) (z:ASEPFiniteRangeMarkedState D):
    (asepFiniteRangeMarkedSetIndicator D A hA).1 z=if z∈A then 1 else 0:=rfl

theorem asepFiniteRangeMarkedCylinderSetMeasurable (D:Finset Site) (A:Set (ASEPFiniteRangeMarkedState D)) (hA:ASEPFiniteRangeMarkedCylinderSet D A):
    MeasurableSet A:=by
  have hm:=asepFiniteRangeMarkedSupObservableMeasurable D (asepFiniteRangeMarkedSetIndicator D A hA)
  have he:A=(fun z=>(asepFiniteRangeMarkedSetIndicator D A hA).1 z) ⁻¹' {(1:ℂ)}:=by
    ext z
    rw [Set.mem_preimage,asepFiniteRangeMarkedSetIndicatorApply]
    by_cases h:z∈A <;> simp [h]
  rw [he]
  exact hm (measurableSet_singleton _)

theorem asepFiniteRangeMarkedCylinderGenerate (D:Finset Site):
    (inferInstance:MeasurableSpace (ASEPFiniteRangeMarkedState D))=MeasurableSpace.generateFrom {s|ASEPFiniteRangeMarkedCylinderSet D s}:=by
  apply le_antisymm
  · change MeasurableSpace.comap Prod.fst (inferInstance:MeasurableSpace ActualPalmConfig)⊔
      MeasurableSpace.comap Prod.snd (inferInstance:MeasurableSpace (ASEPFiniteRangeCountRegister D))≤_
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
  · exact MeasurableSpace.generateFrom_le (asepFiniteRangeMarkedCylinderSetMeasurable D)

theorem asepFiniteRangeMarkedCylinderPiSystem (D:Finset Site):IsPiSystem {s:Set (ASEPFiniteRangeMarkedState D)|ASEPFiniteRangeMarkedCylinderSet D s}:=by
  intro s hs t ht _
  obtain ⟨V,hV⟩:=hs
  obtain ⟨W,hW⟩:=ht
  refine ⟨V∪W,?_⟩
  intro η ξ c h
  simp only [Set.mem_inter_iff,hV η ξ c (fun x hx=>h x (Finset.mem_union_left _ hx)),
    hW η ξ c (fun x hx=>h x (Finset.mem_union_right _ hx))]

theorem asepFiniteRangeMarkedTransitionCylinder (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (t:ℝ) (ht:0≤t)
    (u:ASEPFiniteRangeMarkedState D) (A:Set (ASEPFiniteRangeMarkedState D)) (hA:ASEPFiniteRangeMarkedCylinderSet D A):
    asepFiniteRangeMarkedTransitionMeasure D p hp t ht u A=
      ENNReal.ofReal ((asepFiniteRangeMarkedInfiniteSupSemigroup D p hp t ht (asepFiniteRangeMarkedSetIndicator D A hA)).1 u).re:=by
  let μ:=asepFiniteRangeMarkedTransitionMeasure D p hp t ht u
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedTransitionProbability D p hp t ht u
  have H:=asepFiniteRangeMarkedTransitionSupIntegral D p hp t ht u (asepFiniteRangeMarkedSetIndicator D A hA)
  have he:(fun z=>(asepFiniteRangeMarkedSetIndicator D A hA).1 z)=A.indicator (fun _=>(1:ℂ)):=by
    funext z;rw [asepFiniteRangeMarkedSetIndicatorApply];by_cases h:z∈A <;> simp [Set.indicator,h]
  rw [he,integral_indicator (asepFiniteRangeMarkedCylinderSetMeasurable D A hA),integral_const,Measure.real,
    Measure.restrict_apply MeasurableSet.univ,Set.univ_inter] at H
  change (ENNReal.toReal (μ A):ℝ) • (1:ℂ)=_ at H
  rw [Complex.real_smul,mul_one] at H
  have h:=congrArg Complex.re H
  rw [Complex.ofReal_re] at h
  rw [←h,ENNReal.ofReal_toReal (measure_ne_top μ A)]

#print axioms asepFiniteRangeMarkedSetIndicatorApply
#print axioms asepFiniteRangeMarkedCylinderSetMeasurable
#print axioms asepFiniteRangeMarkedCylinderGenerate
#print axioms asepFiniteRangeMarkedCylinderPiSystem
#print axioms asepFiniteRangeMarkedTransitionCylinder
end
end ASEPTwoPin
