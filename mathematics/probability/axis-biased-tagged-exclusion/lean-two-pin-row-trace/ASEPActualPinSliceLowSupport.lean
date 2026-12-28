import ASEPActualFreeLowSupport
import ASEPActualParentFreeSymbolGap
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualPinProductLowSupport (m:ℕ) (δ:ℝ) (g:Finset Site→ℂ)
    (hg:Summable fun B=>‖g B‖^2):
    let v:=freeTupleSpectrum (actualFreeTupleSeq (m+1) (actualPhysicalBallProjection (m+1) (by omega) δ g hg) (actualPhysicalBallL2 (m+1) (by omega) δ g hg))
    ∀ᵐ z:FreeTupleTorus m ∂volume,∀ᵐ q:UnitTorus2 ∂volume,
      q∉shiftedRadiusDisk (freeTotalMomentum z) δ→pinProductSpectrum v (z,q)=0:=by
  intro v
  have h:=actualFreeLowSupport (m+1) (by omega) δ g hg
  have hm:=MeasurePreserving.symm (freePinTorusSplit m) (freePinTorusSplit_MP m)
  have hprod:=hm.quasiMeasurePreserving.ae h
  have hh:∀ᵐ w:FreeTupleTorus m×UnitTorus2 ∂ ((volume:Measure (FreeTupleTorus m)).prod (volume:Measure UnitTorus2)), w.2∉shiftedRadiusDisk (freeTotalMomentum w.1) δ→pinProductSpectrum v w=0:=by
    filter_upwards [hprod] with w hw
    intro hs
    apply hw
    rw [freePinTorusSplit_symm,freePinJoin_total]
    exact lt_of_not_ge hs
  exact Measure.ae_ae_of_ae_prod hh

#print axioms actualPinProductLowSupport
end
end ASEPTwoPin
