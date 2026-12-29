import ASEPActualPalmBallisticReferenceRealIntegral
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualReferenceFiberAuxEnergyIntegral (n:ℕ) (hn:0<n) (lam t:ℝ) (hlam:0≤lam) (ht:0≤t) (f:GlobalCloudL2):
    (∫⁻z:UnitTorus2,ENNReal.ofReal (actualReferenceFiberAuxEnergy n lam t (actualReferenceFiberOfSpectrum n hn f (actualReferenceVecL2 f) z)))=
      ENNReal.ofReal lam*homogeneousSqMass n f+ENNReal.ofReal (t/4)*complexExchangeEnergy n f:=by
  let M:=fun z:UnitTorus2=>actualFiberMass n (actualReferenceFiberOfSpectrum n hn f (actualReferenceVecL2 f) z)
  let E:=fun z:UnitTorus2=>actualFiberEnergy n (actualReferenceFiberOfSpectrum n hn f (actualReferenceVecL2 f) z)
  have hM:AEMeasurable M volume:=actualReferenceFiberMass_measurable n hn f (actualReferenceVecL2 f)
  have hE:AEMeasurable E volume:=actualReferenceFiberEnergy_measurable n hn f (actualReferenceVecL2 f)
  have he:(fun z:UnitTorus2=>ENNReal.ofReal (actualReferenceFiberAuxEnergy n lam t (actualReferenceFiberOfSpectrum n hn f (actualReferenceVecL2 f) z)))=ᵐ[volume]
      fun z=>ENNReal.ofReal lam*M z+ENNReal.ofReal (t/4)*E z:=by
    filter_upwards [actualReferenceSpectrum_finite n hn f] with z hz
    change ENNReal.ofReal (lam*(M z).toReal+(t/4)*(E z).toReal)=_
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hlam, ENNReal.ofReal_mul (by positivity:0≤t/4),
      ENNReal.ofReal_toReal hz.1, ENNReal.ofReal_toReal hz.2]
  rw [lintegral_congr_ae he,lintegral_add_left' (aemeasurable_const.mul hM),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  unfold M E
  rw [actualReferenceMassDirectIntegral,actualReferenceEnergyDirectIntegral]

#print axioms actualReferenceFiberAuxEnergyIntegral
end
end ASEPTwoPin
