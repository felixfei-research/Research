import ASEPActualMomentumBallBoundary
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualFreeBallExactMultiplier (n:ℕ) (hn:0<n) (δ:ℝ) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    (freeTupleSpectrum (actualFreeTupleSeq n (actualPhysicalBallProjection n hn δ g hg) (actualPhysicalBallL2 n hn δ g hg)):FreeTupleTorus n→ℂ)=ᵐ[volume]
      fun z=>if physicalMomentumRadius (freeTotalMomentum z)≤δ then freeTupleSpectrum (actualFreeTupleSeq n g hg) z else 0:=by
  let u:=actualFreeTupleSeq n g hg
  let v:=actualFreeTupleSeq n (actualPhysicalBallProjection n hn δ g hg) (actualPhysicalBallL2 n hn δ g hg)
  let w:=actualFreeTupleSeq n (actualPhysicalHighProjection n hn δ g hg) (actualPhysicalHighProjectionL2 n hn δ g hg)
  have h:u=v+w:=by
    apply lp.ext;funext k
    rw [lp.coeFn_add]
    change tupleZeroExtension g (freeTupleIndexEquiv n k)=
      tupleZeroExtension (actualPhysicalBallProjection n hn δ g hg) (freeTupleIndexEquiv n k)+
      tupleZeroExtension (actualPhysicalHighProjection n hn δ g hg) (freeTupleIndexEquiv n k)
    unfold tupleZeroExtension actualPhysicalHighProjection
    split_ifs <;> ring
  have hs:freeTupleSpectrum u=freeTupleSpectrum v+freeTupleSpectrum w:=by
    rw [h];unfold freeTupleSpectrum;rw [map_add]
  filter_upwards [actualFreeLowSupport n hn δ g hg,actualFreeHighSupport n hn δ g hg,actualFreeTotalRadiusBoundaryNull n hn δ,Lp.coeFn_add (freeTupleSpectrum v) (freeTupleSpectrum w)] with z hlo hhi hbd hadd
  change freeTupleSpectrum v z=if physicalMomentumRadius (freeTotalMomentum z)≤δ then freeTupleSpectrum u z else 0
  by_cases hz:physicalMomentumRadius (freeTotalMomentum z)≤δ
  · rw [if_pos hz,hs,hadd,Pi.add_apply]
    have hh:physicalMomentumRadius (freeTotalMomentum z)<δ:=lt_of_le_of_ne hz hbd
    have hw:freeTupleSpectrum w z=0:=hhi hh
    rw [hw,add_zero]
  · rw [if_neg hz]
    exact hlo (lt_of_not_ge hz)
#print axioms actualFreeBallExactMultiplier
end
end ASEPTwoPin
