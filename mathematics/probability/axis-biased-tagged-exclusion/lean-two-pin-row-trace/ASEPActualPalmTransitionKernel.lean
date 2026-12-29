import ASEPActualPalmTransitionMeasure
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 6000000

theorem actualPalmCylinderGenerate:
    (inferInstance:MeasurableSpace (Site→Bool))=MeasurableSpace.generateFrom {s|ActualPalmCylinderSet s}:=by
  apply le_antisymm
  · change MeasurableSpace.pi≤_
    unfold MeasurableSpace.pi
    apply iSup_le
    intro x s hs
    obtain ⟨t,ht,rfl⟩:=MeasurableSpace.measurableSet_comap.mp hs
    apply MeasurableSpace.measurableSet_generateFrom
    exact ⟨{x},fun η ξ h=>by simpa [Set.mem_preimage] using congrArg (fun z:Bool=>z∈t) (h x (Finset.mem_singleton_self _)) |>.to_iff⟩
  · exact MeasurableSpace.generateFrom_le (fun s hs=>actualPalmCylinderSetMeasurable hs)

theorem actualPalmCylinderPiSystem:IsPiSystem {s:Set (Site→Bool)|ActualPalmCylinderSet s}:=by
  intro s hs t ht _
  exact actualPalmCylinderSetInter hs ht

theorem actualPalmTransitionMeasureMeasurable (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t):
    Measurable (actualPalmTransitionMeasure ρ hρ hρ1 p hp t ht):=by
  let K:=actualPalmTransitionMeasure ρ hρ hρ1 p hp t ht
  apply Measure.measurable_of_measurable_coe
  intro s hs
  refine MeasurableSpace.induction_on_inter (C:=fun s _=>Measurable (fun η=>K η s)) actualPalmCylinderGenerate actualPalmCylinderPiSystem ?_ ?_ ?_ ?_ s hs
  · simp
  · intro s hs
    change ActualPalmCylinderSet s at hs
    simp_rw [show ∀η,K η s=ENNReal.ofReal ((actualPalmInfiniteSupSemigroup ρ hρ hρ1 p hp t ht (actualPalmCylinderIndicator s hs)).1 η).re from fun η=>actualPalmTransitionMeasureCylinder ρ hρ hρ1 p hp t ht η s hs]
    exact (Complex.measurable_re.comp (actualPalmSupObservableMeasurable _)).ennreal_ofReal
  · intro s hs h
    have he:∀η,K η sᶜ=1-K η s:=by
      intro η
      haveI:IsProbabilityMeasure (K η):=actualPalmTransitionMeasureProbability ρ hρ hρ1 p hp t ht η
      rw [measure_compl hs (measure_ne_top _ _),measure_univ]
    simp_rw [he]
    exact measurable_const.sub h
  · intro f hdis hf hm
    have he:∀η,K η (⋃i,f i)=∑'i,K η (f i):=fun η=>measure_iUnion hdis hf
    simp_rw [he]
    exact Measurable.ennreal_tsum hm

theorem actualPalmCylinderProbabilityMeasureExt (μ ν:Measure (Site→Bool)) [IsProbabilityMeasure μ]
    (h:∀s,ActualPalmCylinderSet s→μ s=ν s):μ=ν:=by
  apply Measure.ext_of_generateFrom_of_iUnion {s|ActualPalmCylinderSet s} (fun _:ℕ=>univ) actualPalmCylinderGenerate actualPalmCylinderPiSystem
  · change (⋃_:ℕ,(univ:Set (Site→Bool)))=univ;ext η;simp
  · intro i;exact ⟨∅,fun _ _ _=>Iff.rfl⟩
  · intro i;rw [measure_univ];exact ENNReal.one_ne_top
  · exact h

#print axioms actualPalmCylinderGenerate
#print axioms actualPalmCylinderPiSystem
#print axioms actualPalmTransitionMeasureMeasurable
#print axioms actualPalmCylinderProbabilityMeasureExt
end
end ASEPTwoPin
