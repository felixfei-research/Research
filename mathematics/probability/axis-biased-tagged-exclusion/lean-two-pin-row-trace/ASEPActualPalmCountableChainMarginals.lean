import ASEPActualPalmCountableChainMeasure
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 7000000

def actualPalmHistoryFlatten (n:ℕ) (g:Fin (n+1)→ActualPalmConfig):Fin (n+1)×Site→Bool:=fun k=>g k.1 k.2

def actualPalmHistoryUnflatten (n:ℕ) (g:Fin (n+1)×Site→Bool):Fin (n+1)→ActualPalmConfig:=fun i x=>g (i,x)

theorem actualPalmHistoryFlattenMeasurable (n:ℕ):Measurable (actualPalmHistoryFlatten n):=
  measurable_pi_lambda _ fun k=>(measurable_pi_apply k.2).comp (measurable_pi_apply k.1)

theorem actualPalmHistoryUnflattenMeasurable (n:ℕ):Measurable (actualPalmHistoryUnflatten n):=
  measurable_pi_lambda _ fun i=>measurable_pi_lambda _ fun x=>measurable_pi_apply (i,x)

theorem actualPalmChainPrefixCylinder (n:ℕ) (s:Set (Fin (n+1)×Site→Bool)) (hs:ActualBoolCylinderSet s):
    ActualBoolCylinderSet ((actualPalmHistoryFlatten n∘actualPalmChainPathRestrict n) ⁻¹' s)∧
      ActualPalmChainTimeSupport n ((actualPalmHistoryFlatten n∘actualPalmChainPathRestrict n) ⁻¹' s):=by
  obtain ⟨V,hV⟩:=hs
  let f:=fun k:Fin (n+1)×Site=>(k.1.1,k.2)
  constructor
  · refine ⟨V.image f,fun a b h=>?_⟩
    apply hV
    intro k hk
    exact h (f k) (Finset.mem_image.mpr ⟨k,hk,rfl⟩)
  · intro a b h
    apply hV
    intro k hk
    exact h (f k) (by change k.1.val≤n;exact Nat.le_of_lt_succ k.1.2)

theorem actualPalmCountableChainPrefixLaw (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (dt:ℕ→ℝ) (hdt:∀i,0≤dt i) (n:ℕ):
    Measure.map (actualPalmChainPathRestrict n) (actualPalmCountableChainMeasure ρ hρ hρ1 p hp dt hdt)=
      actualPalmFiniteChainLaw ρ hρ hρ1 p hp dt hdt n:=by
  let μ:=actualPalmCountableChainMeasure ρ hρ hρ1 p hp dt hdt
  let ν:=actualPalmFiniteChainLaw ρ hρ hρ1 p hp dt hdt n
  let f:=actualPalmHistoryFlatten n
  let g:=actualPalmHistoryUnflatten n
  let r:=actualPalmChainPathRestrict n
  haveI:IsProbabilityMeasure ν:=actualPalmFiniteChainProbability ρ hρ hρ1 p hp dt hdt n
  haveI:IsProbabilityMeasure μ:=actualPalmCountableChainProbability ρ hρ hρ1 p hp dt hdt
  haveI:IsProbabilityMeasure (Measure.map (f∘r) μ):=⟨by rw [Measure.map_apply ((actualPalmHistoryFlattenMeasurable n).comp (actualPalmChainPathRestrictMeasurable n)) MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  have H:Measure.map (f∘r) μ=Measure.map f ν:=by
    apply actualBoolProbabilityMeasureExt
    intro s hs
    have Hs:=actualPalmChainPrefixCylinder n s hs
    rw [Measure.map_apply ((actualPalmHistoryFlattenMeasurable n).comp (actualPalmChainPathRestrictMeasurable n)) (actualBoolCylinderSetMeasurable hs),
      Measure.map_apply (actualPalmHistoryFlattenMeasurable n) (actualBoolCylinderSetMeasurable hs)]
    rw [actualPalmCountableChainCylinder ρ hρ hρ1 p hp dt hdt _ Hs.1 n Hs.2]
    congr 1
    ext a
    change f (r (actualPalmChainPathFill n a))∈s↔f a∈s
    unfold r;rw [actualPalmChainPathRestrictFill]
  rw [←Measure.map_map (actualPalmHistoryFlattenMeasurable n) (actualPalmChainPathRestrictMeasurable n)] at H
  have H':=congrArg (Measure.map g) H
  rw [Measure.map_map (actualPalmHistoryUnflattenMeasurable n) (actualPalmHistoryFlattenMeasurable n),Measure.map_map (actualPalmHistoryUnflattenMeasurable n) (actualPalmHistoryFlattenMeasurable n)] at H'
  have he:g∘f=id:=rfl
  rw [he,Measure.map_id,Measure.map_id] at H'
  exact H'

theorem actualPalmCountableChainStationaryMarginal (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (dt:ℕ→ℝ) (hdt:∀i,0≤dt i) (n:ℕ):
    Measure.map (fun a:ActualPalmChainPath=>fun x:Site=>a (n,x)) (actualPalmCountableChainMeasure ρ hρ hρ1 p hp dt hdt)=
      actualPalmBernoulliMeasure ρ hρ hρ1:=by
  change Measure.map ((fun h:Fin (n+1)→ActualPalmConfig=>h (Fin.last n))∘actualPalmChainPathRestrict n) _=_
  rw [←Measure.map_map (measurable_pi_apply _) (actualPalmChainPathRestrictMeasurable n),actualPalmCountableChainPrefixLaw,
    actualPalmFiniteChainLatest]

#print axioms actualPalmHistoryFlattenMeasurable
#print axioms actualPalmChainPrefixCylinder
#print axioms actualPalmCountableChainPrefixLaw
#print axioms actualPalmCountableChainStationaryMarginal
end
end ASEPTwoPin
