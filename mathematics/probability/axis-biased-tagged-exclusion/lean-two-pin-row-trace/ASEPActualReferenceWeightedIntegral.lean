import ASEPActualReferenceWeightedFiber
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualReferenceWeightedTupleIntegral (n:ℕ) (hn:0<n) (g:Finset Site→ℂ)
    (hg:Summable fun B=>‖g B‖^2) (hE:complexExchangeEnergy n g≠⊤):
    (∫⁻ z:UnitTorus2,
      (∑' m:ActualTupleMove n,actualTupleMoveMass (actualReferenceFiberOfSpectrum n hn g hg z) m) /
        ENNReal.ofReal (referenceFiberLog n z))≤(36000*(n:ℝ≥0∞))*complexExchangeEnergy n g:=by
  calc
    _ ≤ ∫⁻ z:UnitTorus2,(36000*(n:ℝ≥0∞))*actualFiberEnergy n (actualReferenceFiberOfSpectrum n hn g hg z):=
      lintegral_mono_ae (actualReferenceWeightedTupleBound n hn g hg hE)
    _ = _ :=by
      exact (lintegral_const_mul' (36000*(n:ℝ≥0∞)) (fun z:UnitTorus2=>actualFiberEnergy n (actualReferenceFiberOfSpectrum n hn g hg z)) (by finiteness)).trans (congrArg (fun x:ℝ≥0∞=>(36000*(n:ℝ≥0∞))*x) (actualReferenceEnergyDirectIntegral n hn g hg))
#print axioms actualReferenceWeightedTupleIntegral
end
end ASEPTwoPin
