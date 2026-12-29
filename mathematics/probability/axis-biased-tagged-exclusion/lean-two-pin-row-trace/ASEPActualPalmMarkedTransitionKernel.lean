import ASEPActualPalmMarkedCylinderEvents
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 6000000

theorem actualPalmMarkedTransitionMeasureMeasurable (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t):
    Measurable (actualPalmMarkedTransitionMeasure p hp t ht):=by
  let K:=actualPalmMarkedTransitionMeasure p hp t ht
  apply Measure.measurable_of_measurable_coe
  intro s hs
  refine MeasurableSpace.induction_on_inter (C:=fun s _=>Measurable (fun η=>K η s)) actualPalmMarkedCylinderGenerate actualPalmMarkedCylinderPiSystem ?_ ?_ ?_ ?_ s hs
  · simp
  · intro s hs
    change ActualPalmMarkedCylinderSet s at hs
    simp_rw [show ∀η,K η s=ENNReal.ofReal ((actualPalmMarkedInfiniteSupSemigroup p hp t ht (actualPalmMarkedSetIndicator s hs)).1 η).re from fun η=>actualPalmMarkedTransitionCylinder p hp t ht η s hs]
    exact (Complex.measurable_re.comp (actualPalmMarkedSupObservableMeasurable _)).ennreal_ofReal
  · intro s hs h
    have he:∀η,K η sᶜ=1-K η s:=by
      intro η
      haveI:IsProbabilityMeasure (K η):=actualPalmMarkedTransitionProbability p hp t ht η
      rw [measure_compl hs (measure_ne_top _ _),measure_univ]
    simp_rw [he]
    exact measurable_const.sub h
  · intro f hdis hf hm
    have he:∀η,K η (⋃i,f i)=∑'i,K η (f i):=fun η=>measure_iUnion hdis hf
    simp_rw [he]
    exact Measurable.ennreal_tsum hm

theorem actualPalmMarkedCylinderProbabilityMeasureExt (μ ν:Measure ActualPalmMarkedState) [IsProbabilityMeasure μ]
    (h:∀s,ActualPalmMarkedCylinderSet s→μ s=ν s):μ=ν:=by
  apply Measure.ext_of_generateFrom_of_iUnion {s|ActualPalmMarkedCylinderSet s} (fun _:ℕ=>univ) actualPalmMarkedCylinderGenerate actualPalmMarkedCylinderPiSystem
  · change (⋃_:ℕ,(univ:Set ActualPalmMarkedState))=univ;ext η;simp
  · intro i;exact ⟨∅,fun _ _ _ _=>Iff.rfl⟩
  · intro i;rw [measure_univ];exact ENNReal.one_ne_top
  · exact h

#print axioms actualPalmMarkedTransitionMeasureMeasurable
#print axioms actualPalmMarkedCylinderProbabilityMeasureExt
end
end ASEPTwoPin
