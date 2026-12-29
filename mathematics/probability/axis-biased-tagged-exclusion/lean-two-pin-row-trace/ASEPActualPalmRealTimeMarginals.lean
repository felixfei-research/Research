import ASEPActualPalmRealTimeMeasure
import ASEPActualPalmCountableChainMarginals
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmRealTimeGridCylinder (S:Finset ℝ) (hS:S.Nonempty)
    (s:Set (Fin (actualPalmTimeSize S+1)×Site→Bool)) (hs:ActualBoolCylinderSet s):
    ActualBoolCylinderSet ((actualPalmHistoryFlatten _∘actualPalmRealTimeRestrict S hS) ⁻¹' s)∧
      ActualPalmRealTimeSupport S ((actualPalmHistoryFlatten _∘actualPalmRealTimeRestrict S hS) ⁻¹' s):=by
  obtain ⟨V,hV⟩:=hs
  let f:=fun k:Fin (actualPalmTimeSize S+1)×Site=>(actualPalmTimeGrid S hS k.1,k.2)
  constructor
  · refine ⟨V.image f,fun a b h=>?_⟩
    apply hV
    intro k hk
    exact h (f k) (Finset.mem_image.mpr ⟨k,hk,rfl⟩)
  · intro a b h
    apply hV
    intro k hk
    exact h (f k) (Finset.orderEmbOfFin_mem S (actualPalmTimeCard S hS) k.1)

theorem actualPalmRealTimeGridLaw (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (S:Finset ℝ) (hS:S.Nonempty):
    Measure.map (actualPalmRealTimeRestrict S hS) (actualPalmRealTimeMeasure ρ hρ hρ1 p hp)=
      actualPalmTimeSetLaw ρ hρ hρ1 p hp S hS:=by
  let μ:=actualPalmRealTimeMeasure ρ hρ hρ1 p hp
  let ν:=actualPalmTimeSetLaw ρ hρ hρ1 p hp S hS
  let f:=actualPalmHistoryFlatten (actualPalmTimeSize S)
  let g:=actualPalmHistoryUnflatten (actualPalmTimeSize S)
  let r:=actualPalmRealTimeRestrict S hS
  haveI:IsProbabilityMeasure ν:=actualPalmTimeSetLawProbability ρ hρ hρ1 p hp S hS
  haveI:IsProbabilityMeasure μ:=actualPalmRealTimeProbability ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure (Measure.map (f∘r) μ):=⟨by rw [Measure.map_apply ((actualPalmHistoryFlattenMeasurable _).comp (actualPalmRealTimeRestrictMeasurable S hS)) MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  have H:Measure.map (f∘r) μ=Measure.map f ν:=by
    apply actualBoolProbabilityMeasureExt
    intro s hs
    have Hs:=actualPalmRealTimeGridCylinder S hS s hs
    rw [Measure.map_apply ((actualPalmHistoryFlattenMeasurable _).comp (actualPalmRealTimeRestrictMeasurable S hS)) (actualBoolCylinderSetMeasurable hs),
      Measure.map_apply (actualPalmHistoryFlattenMeasurable _) (actualBoolCylinderSetMeasurable hs)]
    rw [actualPalmRealTimeCylinder ρ hρ hρ1 p hp _ Hs.1 S hS Hs.2]
    congr 1
    ext a
    change f (r (actualPalmRealTimeFill S hS a))∈s↔f a∈s
    unfold r;rw [actualPalmRealTimeRestrictFill]
  rw [←Measure.map_map (actualPalmHistoryFlattenMeasurable _) (actualPalmRealTimeRestrictMeasurable S hS)] at H
  have H':=congrArg (Measure.map g) H
  rw [Measure.map_map (actualPalmHistoryUnflattenMeasurable _) (actualPalmHistoryFlattenMeasurable _),Measure.map_map (actualPalmHistoryUnflattenMeasurable _) (actualPalmHistoryFlattenMeasurable _)] at H'
  have he:g∘f=id:=rfl
  rw [he,Measure.map_id,Measure.map_id] at H'
  exact H'

theorem actualPalmRealTimeStationaryMarginal (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (t:ℝ):
    Measure.map (fun a:ActualPalmRealTimePath=>fun x:Site=>a (t,x)) (actualPalmRealTimeMeasure ρ hρ hρ1 p hp)=
      actualPalmBernoulliMeasure ρ hρ hρ1:=by
  let S:Finset ℝ:={t}
  have hS:S.Nonempty:=Finset.singleton_nonempty _
  have hsize:actualPalmTimeSize S=0:=by simp [actualPalmTimeSize,S]
  let i:Fin (actualPalmTimeSize S+1):=0
  have hi:actualPalmTimeGrid S hS i=t:=Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem S (actualPalmTimeCard S hS) i)
  have he:(fun a:ActualPalmRealTimePath=>fun x:Site=>a (t,x))=
      (fun h:Fin (actualPalmTimeSize S+1)→ActualPalmConfig=>h i)∘actualPalmRealTimeRestrict S hS:=by
    funext a x
    change a (t,x)=a (actualPalmTimeGrid S hS i,x)
    rw [hi]
  rw [he,←Measure.map_map (measurable_pi_apply i) (actualPalmRealTimeRestrictMeasurable S hS),actualPalmRealTimeGridLaw]
  unfold actualPalmTimeSetLaw i
  have H (n:ℕ) (hn:n=0) (τ:Fin (n+1)→ℝ) (hτ:Monotone τ):
      Measure.map (fun h:Fin (n+1)→ActualPalmConfig=>h 0) (actualPalmFiniteGridLaw ρ hρ hρ1 p hp n τ hτ)=actualPalmBernoulliMeasure ρ hρ hρ1:=by
    subst n
    have hm:Measurable (fun η:ActualPalmConfig=>fun _:Fin 1=>η):=measurable_pi_lambda _ fun _=>measurable_id
    have hr:Measurable (fun h:Fin 1→ActualPalmConfig=>h 0):=measurable_pi_apply _
    rw [actualPalmFiniteGridLaw,Measure.map_map hr hm]
    exact Measure.map_id
  exact H _ hsize _ _

#print axioms actualPalmRealTimeGridCylinder
#print axioms actualPalmRealTimeGridLaw
#print axioms actualPalmRealTimeStationaryMarginal
end
end ASEPTwoPin
