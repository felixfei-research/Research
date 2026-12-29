import ASEPFiniteRangeMarkedCylinderEvents
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 6000000

theorem asepFiniteRangeMarkedTransitionMeasureMeasurable (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t):
    Measurable (asepFiniteRangeMarkedTransitionMeasure D p hp t ht):=by
  let K:=asepFiniteRangeMarkedTransitionMeasure D p hp t ht
  apply Measure.measurable_of_measurable_coe
  intro s hs
  refine MeasurableSpace.induction_on_inter (C:=fun s _=>Measurable (fun η=>K η s)) (asepFiniteRangeMarkedCylinderGenerate D) (asepFiniteRangeMarkedCylinderPiSystem D) ?_ ?_ ?_ ?_ s hs
  · simp
  · intro s hs
    change ASEPFiniteRangeMarkedCylinderSet D s at hs
    simp_rw [show ∀η,K η s=ENNReal.ofReal ((asepFiniteRangeMarkedInfiniteSupSemigroup D p hp t ht (asepFiniteRangeMarkedSetIndicator D s hs)).1 η).re from fun η=>asepFiniteRangeMarkedTransitionCylinder D p hp t ht η s hs]
    exact (Complex.measurable_re.comp (asepFiniteRangeMarkedSupObservableMeasurable D _)).ennreal_ofReal
  · intro s hs h
    have he:∀η,K η sᶜ=1-K η s:=by
      intro η
      haveI:IsProbabilityMeasure (K η):=asepFiniteRangeMarkedTransitionProbability D p hp t ht η
      rw [measure_compl hs (measure_ne_top _ _),measure_univ]
    simp_rw [he]
    exact measurable_const.sub h
  · intro f hdis hf hm
    have he:∀η,K η (⋃i,f i)=∑'i,K η (f i):=fun η=>measure_iUnion hdis hf
    simp_rw [he]
    exact Measurable.ennreal_tsum hm

theorem asepFiniteRangeMarkedCylinderProbabilityMeasureExt (D:Finset Site) (μ ν:Measure (ASEPFiniteRangeMarkedState D)) [IsProbabilityMeasure μ]
    (h:∀s,ASEPFiniteRangeMarkedCylinderSet D s→μ s=ν s):μ=ν:=by
  apply Measure.ext_of_generateFrom_of_iUnion {s|ASEPFiniteRangeMarkedCylinderSet D s} (fun _:ℕ=>univ) (asepFiniteRangeMarkedCylinderGenerate D) (asepFiniteRangeMarkedCylinderPiSystem D)
  · change (⋃_:ℕ,(univ:Set (ASEPFiniteRangeMarkedState D)))=univ;ext η;simp
  · intro i;exact ⟨∅,fun _ _ _ _=>Iff.rfl⟩
  · intro i;rw [measure_univ];exact ENNReal.one_ne_top
  · exact h

#print axioms asepFiniteRangeMarkedTransitionMeasureMeasurable
#print axioms asepFiniteRangeMarkedCylinderProbabilityMeasureExt
end
end ASEPTwoPin
