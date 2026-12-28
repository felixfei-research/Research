import ASEPActualDegreeOneFreeTuplePin
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
open Classical
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure ( AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

def actualOnePinGreenLog (z:UnitTorus2):ℝ:=Real.log (2+2/scalarTorusSymbol z)
def actualOnePinGreenScale (z:UnitTorus2):ℝ:=if 0<scalarTorusSymbol z then (actualOnePinGreenLog z^2)⁻¹ else 0

theorem actualOnePinGreenLog_pos (z:UnitTorus2):0<actualOnePinGreenLog z:=by
  unfold actualOnePinGreenLog
  apply Real.log_pos
  have h:0≤2/scalarTorusSymbol z:=div_nonneg (by norm_num) (scalarTorusSymbol_nonneg _)
  linarith

theorem actualOnePinGreenScale_measurable:Measurable actualOnePinGreenScale:=by
  unfold actualOnePinGreenScale actualOnePinGreenLog
  exact Measurable.ite (measurableSet_lt measurable_const scalarTorusSymbol_continuous.measurable)
    ((measurable_const.add (measurable_const.div scalarTorusSymbol_continuous.measurable)).log.pow_const 2).inv measurable_const

theorem actualOnePinGreenScaleExact (z:FreeTupleTorus 1):parentGreenScale z=actualOnePinGreenScale (actualOneTupleTorusEquiv z):=by
  unfold parentGreenScale actualOnePinGreenScale actualOnePinGreenLog
  rw [actualOneTupleSymbol]
  norm_num

theorem actualDegreeOnePinTraceGreen (a:Site) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2)
    (hE:complexExchangeEnergy 2 g≠⊤):
    let v:=actualOneTupleLine (pinSlice a g) (pinSlice_l2 g a hg)
    (∫⁻ z:UnitTorus2,ENNReal.ofReal (actualOnePinGreenScale z*‖jointMomentumSpectrum v z‖^2))≤
      (2304000:ℝ≥0∞)*complexExchangeEnergy 2 g:=by
  intro v
  have h:=actualPinGreenWeightedIntegral 1 a g hg hE
  dsimp only at h
  rw [actualOneTupleSpectrumExact] at h
  have hAE:(actualOneTupleTransportL2 (jointMomentumSpectrum v):FreeTupleTorus 1→ℂ)=ᵐ[volume] (jointMomentumSpectrum v) ∘ actualOneTupleTorusEquiv:=
    ((Lp.memLp (jointMomentumSpectrum v)).comp_measurePreserving actualOneTupleTorusEquiv_MP).coeFn_toLp
  have hEq:(∫⁻ z:FreeTupleTorus 1,ENNReal.ofReal (parentGreenScale z*‖actualOneTupleTransportL2 (jointMomentumSpectrum v) z‖^2))=
    ∫⁻ z:UnitTorus2,ENNReal.ofReal (actualOnePinGreenScale z*‖jointMomentumSpectrum v z‖^2):=by
    rw [←actualOneTupleTorusEquiv_MP.lintegral_comp_emb actualOneTupleTorusEquiv.measurableEmbedding]
    apply lintegral_congr_ae
    filter_upwards [hAE] with z hz
    rw [hz,Function.comp_apply,actualOnePinGreenScaleExact]
  rw [hEq] at h
  norm_num at h
  rw [←mul_assoc] at h
  norm_num at h
  exact h

#print axioms actualDegreeOnePinTraceGreen
end
end ASEPTwoPin
