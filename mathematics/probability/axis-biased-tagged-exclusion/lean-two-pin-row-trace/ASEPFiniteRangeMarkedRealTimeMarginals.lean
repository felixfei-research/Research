import ASEPFiniteRangeMarkedRealTimeMeasure
import ASEPActualPalmCountableChainMarginals
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def asepFiniteRangeMarkedRealTimeRestrict (D:Finset Site) (S:Finset NNReal) (hS:S.Nonempty) (a:(ASEPFiniteRangeMarkedRealTimePath D)):
    Fin (actualPalmMarkedTimeSize S+1)×(ASEPFiniteRangeMarkedCodeIndex D)→Bool :=
  fun k=>a (actualPalmMarkedTimeGrid S hS k.1,k.2)

def asepFiniteRangeMarkedGridCode (D:Finset Site) (n:ℕ) (a:Fin (n+1)→(ASEPFiniteRangeMarkedState D)):
    Fin (n+1)×(ASEPFiniteRangeMarkedCodeIndex D)→Bool :=
  fun k=>asepFiniteRangeMarkedCode D (a k.1) k.2

theorem asepFiniteRangeMarkedGridCodeMeasurable (D:Finset Site) (n:ℕ):Measurable (asepFiniteRangeMarkedGridCode D n):=
  measurable_pi_lambda _ fun k=>(asepFiniteRangeMarkedCodeMeasurable D k.2).comp (measurable_pi_apply k.1)

theorem asepFiniteRangeMarkedRealTimeRestrictMeasurable (D:Finset Site) (S:Finset NNReal) (hS:S.Nonempty):
    Measurable (asepFiniteRangeMarkedRealTimeRestrict D S hS):=
  measurable_pi_lambda _ fun k=>measurable_pi_apply _

theorem asepFiniteRangeMarkedRealTimeRestrictFill (D:Finset Site) (S:Finset NNReal) (hS:S.Nonempty)
    (a:Fin (actualPalmMarkedTimeSize S+1)→(ASEPFiniteRangeMarkedState D)):
    asepFiniteRangeMarkedRealTimeRestrict D S hS (asepFiniteRangeMarkedRealTimeFill D S hS a)=asepFiniteRangeMarkedGridCode D _ a:=by
  funext k
  have h:actualPalmMarkedTimeGrid S hS k.1∈S:=Finset.orderEmbOfFin_mem S (actualPalmMarkedTimeCard S hS) k.1
  unfold asepFiniteRangeMarkedRealTimeRestrict asepFiniteRangeMarkedRealTimeFill asepFiniteRangeMarkedGridCode
  change (if h:actualPalmMarkedTimeGrid S hS k.1∈S then _ else false)=_
  rw [dif_pos h]
  apply congrArg (fun i=>asepFiniteRangeMarkedCode D (a i) k.2)
  apply (actualPalmMarkedTimeIso S hS).injective
  rw [OrderIso.apply_symm_apply]
  apply Subtype.ext
  exact actualPalmMarkedTimeGridIso S hS k.1

theorem asepFiniteRangeMarkedRealTimeGridCylinder (D:Finset Site) (S:Finset NNReal) (hS:S.Nonempty)
    (s:Set (Fin (actualPalmMarkedTimeSize S+1)×(ASEPFiniteRangeMarkedCodeIndex D)→Bool)) (hs:ActualBoolCylinderSet s):
    ActualBoolCylinderSet (asepFiniteRangeMarkedRealTimeRestrict D S hS ⁻¹' s)∧
      ASEPFiniteRangeMarkedRealTimeSupport D S (asepFiniteRangeMarkedRealTimeRestrict D S hS ⁻¹' s):=by
  obtain ⟨V,hV⟩:=hs
  let f:=fun k:Fin (actualPalmMarkedTimeSize S+1)×(ASEPFiniteRangeMarkedCodeIndex D)=>(actualPalmMarkedTimeGrid S hS k.1,k.2)
  constructor
  · refine ⟨V.image f,fun a b h=>?_⟩
    apply hV
    intro k hk
    exact h (f k) (Finset.mem_image.mpr ⟨k,hk,rfl⟩)
  · intro a b h
    apply hV
    intro k hk
    exact h (f k) (Finset.orderEmbOfFin_mem S (actualPalmMarkedTimeCard S hS) k.1)

theorem asepFiniteRangeMarkedRealTimeCodedGridLaw (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (S:Finset NNReal) (hS:S.Nonempty):
    Measure.map (asepFiniteRangeMarkedRealTimeRestrict D S hS) (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)=
      Measure.map (asepFiniteRangeMarkedGridCode D _) (asepFiniteRangeMarkedTimeSetLaw D ρ hρ hρ1 p hp S hS):=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  let ν:=asepFiniteRangeMarkedTimeSetLaw D ρ hρ hρ1 p hp S hS
  haveI:IsProbabilityMeasure ν:=asepFiniteRangeMarkedTimeSetLawProbability D ρ hρ hρ1 p hp S hS
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure (Measure.map (asepFiniteRangeMarkedRealTimeRestrict D S hS) μ):=⟨by rw [Measure.map_apply (asepFiniteRangeMarkedRealTimeRestrictMeasurable D S hS) MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  haveI:IsProbabilityMeasure (Measure.map (asepFiniteRangeMarkedGridCode D _) ν):=⟨by rw [Measure.map_apply (asepFiniteRangeMarkedGridCodeMeasurable D _) MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  apply actualBoolProbabilityMeasureExt
  intro s hs
  have Hs:=asepFiniteRangeMarkedRealTimeGridCylinder D S hS s hs
  rw [Measure.map_apply (asepFiniteRangeMarkedRealTimeRestrictMeasurable D S hS) (actualBoolCylinderSetMeasurable hs),
    Measure.map_apply (asepFiniteRangeMarkedGridCodeMeasurable D _) (actualBoolCylinderSetMeasurable hs)]
  rw [asepFiniteRangeMarkedRealTimeCylinder D ρ hρ hρ1 p hp _ Hs.1 S hS Hs.2]
  congr 1
  ext a
  change asepFiniteRangeMarkedRealTimeRestrict D S hS (asepFiniteRangeMarkedRealTimeFill D S hS a)∈s↔asepFiniteRangeMarkedGridCode D _ a∈s
  rw [asepFiniteRangeMarkedRealTimeRestrictFill]

#print axioms asepFiniteRangeMarkedGridCodeMeasurable
#print axioms asepFiniteRangeMarkedRealTimeRestrictMeasurable
#print axioms asepFiniteRangeMarkedRealTimeRestrictFill
#print axioms asepFiniteRangeMarkedRealTimeGridCylinder
#print axioms asepFiniteRangeMarkedRealTimeCodedGridLaw
end
end ASEPTwoPin
