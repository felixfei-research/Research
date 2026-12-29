import ASEPActualPalmChainCylinderContent
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 6500000

theorem actualBoolCylinderGenerate (ι:Type*):
    (inferInstance:MeasurableSpace (ι→Bool))=MeasurableSpace.generateFrom {s|ActualBoolCylinderSet s}:=by
  apply le_antisymm
  · change MeasurableSpace.pi≤_
    unfold MeasurableSpace.pi
    apply iSup_le
    intro x s hs
    obtain ⟨t,ht,rfl⟩:=MeasurableSpace.measurableSet_comap.mp hs
    apply MeasurableSpace.measurableSet_generateFrom
    exact ⟨{x},fun η ξ h=>by simpa [Set.mem_preimage] using congrArg (fun z:Bool=>z∈t) (h x (Finset.mem_singleton_self _)) |>.to_iff⟩
  · exact MeasurableSpace.generateFrom_le (fun s hs=>actualBoolCylinderSetMeasurable hs)

theorem actualBoolCylinderPiSystem (ι:Type*):IsPiSystem {s:Set (ι→Bool)|ActualBoolCylinderSet s}:=by
  intro s hs t ht _
  exact actualBoolCylinderSetInter hs ht

theorem actualBoolProbabilityMeasureExt (ι:Type*) (μ ν:Measure (ι→Bool)) [IsProbabilityMeasure μ]
    (h:∀s,ActualBoolCylinderSet s→μ s=ν s):μ=ν:=by
  apply Measure.ext_of_generateFrom_of_iUnion {s|ActualBoolCylinderSet s} (fun _:ℕ=>univ) (actualBoolCylinderGenerate ι) (actualBoolCylinderPiSystem ι)
  · change (⋃_:ℕ,(univ:Set (ι→Bool)))=univ;ext η;simp
  · intro i;exact ⟨∅,fun _ _ _=>Iff.rfl⟩
  · intro i;rw [measure_univ];exact ENNReal.one_ne_top
  · exact h

def actualPalmCountableChainOuter (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (dt:ℕ→ℝ) (hdt:∀i,0≤dt i):OuterMeasure ActualPalmChainPath:=
  OuterMeasure.ofFunction (actualPalmChainCylinderContent ρ hρ hρ1 p hp dt hdt) (actualPalmChainCylinderContentEmpty ρ hρ hρ1 p hp dt hdt)

theorem actualPalmCountableChainOuterExact (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (dt:ℕ→ℝ) (hdt:∀i,0≤dt i) (s:Set ActualPalmChainPath) (hs:ActualBoolCylinderSet s):
    actualPalmCountableChainOuter ρ hρ hρ1 p hp dt hdt s=actualPalmChainCylinderContent ρ hρ hρ1 p hp dt hdt s:=by
  apply le_antisymm (OuterMeasure.ofFunction_le s)
  rw [OuterMeasure.ofFunction_apply]
  refine le_iInf fun t=>le_iInf fun hcover=>?_
  by_cases h:∀n,ActualBoolCylinderSet (t n)
  · obtain ⟨I,hI⟩:=(actualBoolCylinderSetCompact hs).elim_finite_subcover t (fun i=>actualBoolCylinderSetOpen (h i)) hcover
    exact (actualPalmChainCylinderCover ρ hρ hρ1 p hp dt hdt s hs t h I hI).trans (ENNReal.sum_le_tsum I)
  · push_neg at h
    obtain ⟨n,hn⟩:=h
    have H:actualPalmChainCylinderContent ρ hρ hρ1 p hp dt hdt (t n)=⊤:=by unfold actualPalmChainCylinderContent;rw [dif_neg hn]
    rw [ENNReal.tsum_eq_top_of_eq_top ⟨n,H⟩]
    exact le_top

theorem actualPalmCountableChainCaratheodory (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (dt:ℕ→ℝ) (hdt:∀i,0≤dt i):
    (inferInstance:MeasurableSpace ActualPalmChainPath)≤(actualPalmCountableChainOuter ρ hρ hρ1 p hp dt hdt).caratheodory:=by
  rw [actualBoolCylinderGenerate (ℕ×Site)]
  apply MeasurableSpace.generateFrom_le
  intro s hs
  exact OuterMeasure.ofFunction_caratheodory (actualPalmChainCylinderContentSplit ρ hρ hρ1 p hp dt hdt s · hs)

def actualPalmCountableChainMeasure (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (dt:ℕ→ℝ) (hdt:∀i,0≤dt i):Measure ActualPalmChainPath:=
  (actualPalmCountableChainOuter ρ hρ hρ1 p hp dt hdt).toMeasure (actualPalmCountableChainCaratheodory ρ hρ hρ1 p hp dt hdt)

theorem actualPalmCountableChainCylinder (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (dt:ℕ→ℝ) (hdt:∀i,0≤dt i) (s:Set ActualPalmChainPath) (hs:ActualBoolCylinderSet s) (n:ℕ) (hn:ActualPalmChainTimeSupport n s):
    actualPalmCountableChainMeasure ρ hρ hρ1 p hp dt hdt s=
      actualPalmFiniteChainLaw ρ hρ hρ1 p hp dt hdt n (actualPalmChainPathFill n ⁻¹' s):=by
  unfold actualPalmCountableChainMeasure OuterMeasure.toMeasure
  rw [Measure.ofMeasurable_apply s (actualBoolCylinderSetMeasurable hs),actualPalmCountableChainOuterExact ρ hρ hρ1 p hp dt hdt s hs,
    actualPalmChainCylinderContentExact ρ hρ hρ1 p hp dt hdt s hs n hn]

theorem actualPalmCountableChainProbability (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (dt:ℕ→ℝ) (hdt:∀i,0≤dt i):
    IsProbabilityMeasure (actualPalmCountableChainMeasure ρ hρ hρ1 p hp dt hdt):=by
  haveI:=actualPalmFiniteChainProbability ρ hρ hρ1 p hp dt hdt 0
  constructor
  rw [actualPalmCountableChainCylinder ρ hρ hρ1 p hp dt hdt univ ⟨∅,fun _ _ _=>Iff.rfl⟩ 0 (fun _ _ _=>Iff.rfl),
    Set.preimage_univ,measure_univ]

#print axioms actualBoolCylinderGenerate
#print axioms actualBoolProbabilityMeasureExt
#print axioms actualPalmCountableChainOuterExact
#print axioms actualPalmCountableChainCaratheodory
#print axioms actualPalmCountableChainCylinder
#print axioms actualPalmCountableChainProbability
end
end ASEPTwoPin
