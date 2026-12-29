import ASEPActualPalmMarkedRealTimeMeasure
import ASEPActualPalmCountableChainMarginals
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def actualPalmMarkedRealTimeRestrict (S:Finset NNReal) (hS:S.Nonempty) (a:ActualPalmMarkedRealTimePath):
    Fin (actualPalmMarkedTimeSize S+1)×ActualPalmMarkedCodeIndex→Bool :=
  fun k=>a (actualPalmMarkedTimeGrid S hS k.1,k.2)

def actualPalmMarkedGridCode (n:ℕ) (a:Fin (n+1)→ActualPalmMarkedState):
    Fin (n+1)×ActualPalmMarkedCodeIndex→Bool :=
  fun k=>actualPalmMarkedCode (a k.1) k.2

theorem actualPalmMarkedGridCodeMeasurable (n:ℕ):Measurable (actualPalmMarkedGridCode n):=
  measurable_pi_lambda _ fun k=>(actualPalmMarkedCodeMeasurable k.2).comp (measurable_pi_apply k.1)

theorem actualPalmMarkedRealTimeRestrictMeasurable (S:Finset NNReal) (hS:S.Nonempty):
    Measurable (actualPalmMarkedRealTimeRestrict S hS):=
  measurable_pi_lambda _ fun k=>measurable_pi_apply _

theorem actualPalmMarkedRealTimeRestrictFill (S:Finset NNReal) (hS:S.Nonempty)
    (a:Fin (actualPalmMarkedTimeSize S+1)→ActualPalmMarkedState):
    actualPalmMarkedRealTimeRestrict S hS (actualPalmMarkedRealTimeFill S hS a)=actualPalmMarkedGridCode _ a:=by
  funext k
  have h:actualPalmMarkedTimeGrid S hS k.1∈S:=Finset.orderEmbOfFin_mem S (actualPalmMarkedTimeCard S hS) k.1
  unfold actualPalmMarkedRealTimeRestrict actualPalmMarkedRealTimeFill actualPalmMarkedGridCode
  change (if h:actualPalmMarkedTimeGrid S hS k.1∈S then _ else false)=_
  rw [dif_pos h]
  apply congrArg (fun i=>actualPalmMarkedCode (a i) k.2)
  apply (actualPalmMarkedTimeIso S hS).injective
  rw [OrderIso.apply_symm_apply]
  apply Subtype.ext
  exact actualPalmMarkedTimeGridIso S hS k.1

theorem actualPalmMarkedRealTimeGridCylinder (S:Finset NNReal) (hS:S.Nonempty)
    (s:Set (Fin (actualPalmMarkedTimeSize S+1)×ActualPalmMarkedCodeIndex→Bool)) (hs:ActualBoolCylinderSet s):
    ActualBoolCylinderSet (actualPalmMarkedRealTimeRestrict S hS ⁻¹' s)∧
      ActualPalmMarkedRealTimeSupport S (actualPalmMarkedRealTimeRestrict S hS ⁻¹' s):=by
  obtain ⟨V,hV⟩:=hs
  let f:=fun k:Fin (actualPalmMarkedTimeSize S+1)×ActualPalmMarkedCodeIndex=>(actualPalmMarkedTimeGrid S hS k.1,k.2)
  constructor
  · refine ⟨V.image f,fun a b h=>?_⟩
    apply hV
    intro k hk
    exact h (f k) (Finset.mem_image.mpr ⟨k,hk,rfl⟩)
  · intro a b h
    apply hV
    intro k hk
    exact h (f k) (Finset.orderEmbOfFin_mem S (actualPalmMarkedTimeCard S hS) k.1)

theorem actualPalmMarkedRealTimeCodedGridLaw (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (S:Finset NNReal) (hS:S.Nonempty):
    Measure.map (actualPalmMarkedRealTimeRestrict S hS) (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)=
      Measure.map (actualPalmMarkedGridCode _) (actualPalmMarkedTimeSetLaw ρ hρ hρ1 p hp S hS):=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  let ν:=actualPalmMarkedTimeSetLaw ρ hρ hρ1 p hp S hS
  haveI:IsProbabilityMeasure ν:=actualPalmMarkedTimeSetLawProbability ρ hρ hρ1 p hp S hS
  haveI:IsProbabilityMeasure μ:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure (Measure.map (actualPalmMarkedRealTimeRestrict S hS) μ):=⟨by rw [Measure.map_apply (actualPalmMarkedRealTimeRestrictMeasurable S hS) MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  haveI:IsProbabilityMeasure (Measure.map (actualPalmMarkedGridCode _) ν):=⟨by rw [Measure.map_apply (actualPalmMarkedGridCodeMeasurable _) MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  apply actualBoolProbabilityMeasureExt
  intro s hs
  have Hs:=actualPalmMarkedRealTimeGridCylinder S hS s hs
  rw [Measure.map_apply (actualPalmMarkedRealTimeRestrictMeasurable S hS) (actualBoolCylinderSetMeasurable hs),
    Measure.map_apply (actualPalmMarkedGridCodeMeasurable _) (actualBoolCylinderSetMeasurable hs)]
  rw [actualPalmMarkedRealTimeCylinder ρ hρ hρ1 p hp _ Hs.1 S hS Hs.2]
  congr 1
  ext a
  change actualPalmMarkedRealTimeRestrict S hS (actualPalmMarkedRealTimeFill S hS a)∈s↔actualPalmMarkedGridCode _ a∈s
  rw [actualPalmMarkedRealTimeRestrictFill]

#print axioms actualPalmMarkedGridCodeMeasurable
#print axioms actualPalmMarkedRealTimeRestrictMeasurable
#print axioms actualPalmMarkedRealTimeRestrictFill
#print axioms actualPalmMarkedRealTimeGridCylinder
#print axioms actualPalmMarkedRealTimeCodedGridLaw
end
end ASEPTwoPin
