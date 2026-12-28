import ASEPActualCommonLowDriftGain
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem physicalHighRadiusLog (n:ℕ) (δ r:ℝ) (hδ:0<δ) (hr:δ≤r):
    (Real.log (2+((n+1:ℕ):ℝ)/r))^2≤(Real.log (2+((n+1:ℕ):ℝ)/δ))^2:=by
  have hrp:0<r:=hδ.trans_le hr
  apply (sq_le_sq₀ _ _).2
  · exact Real.log_le_log (by positivity) (by gcongr)
  · apply Real.log_nonneg
    have h:0≤((n+1:ℕ):ℝ)/r:=by positivity
    linarith
  · apply Real.log_nonneg
    have h:0≤((n+1:ℕ):ℝ)/δ:=by positivity
    linarith

theorem actualReferenceRadiusMass (n:ℕ) (hn:0<n) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (z:UnitTorus2):
    ENNReal.ofReal ((physicalMomentumRadius z)^2)*actualFiberMass n (actualReferenceFiberOfSpectrum n hn g hg z)≤
    8*(n:ℝ≥0∞)*actualFiberEnergy n (actualReferenceFiberOfSpectrum n hn g hg z):=by
  have hh:=actualReferenceFiberGap n hn g hg z
  have hpi:Real.pi^2≤16:=by nlinarith [Real.pi_le_four,Real.pi_pos]
  have hpos:0<Real.pi^2:=by positivity
  have h:physicalMomentumRadius z^2≤4*(4/Real.pi^2*physicalMomentumRadius z^2):=by
    calc
      _≤16*physicalMomentumRadius z^2/Real.pi^2:=(le_div_iff₀ hpos).2 (by nlinarith [mul_le_mul_of_nonneg_right hpi (sq_nonneg (physicalMomentumRadius z))])
      _=_:=by ring
  calc
    _≤ENNReal.ofReal (4*(4/Real.pi^2*physicalMomentumRadius z^2))*actualFiberMass n (actualReferenceFiberOfSpectrum n hn g hg z):=mul_le_mul_right' (ENNReal.ofReal_le_ofReal h) _
    _=4*(ENNReal.ofReal (4/Real.pi^2*physicalMomentumRadius z^2)*actualFiberMass n (actualReferenceFiberOfSpectrum n hn g hg z)):=by rw [ENNReal.ofReal_mul (by norm_num:0≤(4:ℝ)),ENNReal.ofReal_ofNat,mul_assoc]
    _≤_:=by simpa only [←mul_assoc,show (4:ℝ≥0∞)*2=8 by norm_num] using mul_le_mul_left' hh 4

theorem actualHighParentRadiusLogEnergy (n:ℕ) (hn:0<n) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2)
    (δ:ℝ) (hδ:0<δ):
    (∫⁻ z:UnitTorus2, if δ≤physicalMomentumRadius z then
      ENNReal.ofReal ((physicalMomentumRadius z)^2*(Real.log (2+((n+1:ℕ):ℝ)/physicalMomentumRadius z))^2)*actualFiberMass n (actualReferenceFiberOfSpectrum n hn g hg z) else 0)≤
      ENNReal.ofReal ((Real.log (2+((n+1:ℕ):ℝ)/δ))^2)*(8*(n:ℝ≥0∞))*complexExchangeEnergy n g:=by
  let C:=ENNReal.ofReal ((Real.log (2+((n+1:ℕ):ℝ)/δ))^2)
  have hpt (z:UnitTorus2): (if δ≤physicalMomentumRadius z then
      ENNReal.ofReal ((physicalMomentumRadius z)^2*(Real.log (2+((n+1:ℕ):ℝ)/physicalMomentumRadius z))^2)*actualFiberMass n (actualReferenceFiberOfSpectrum n hn g hg z) else 0)≤
      (C*(8*(n:ℝ≥0∞)))*actualFiberEnergy n (actualReferenceFiberOfSpectrum n hn g hg z):=by
    split_ifs with hz
    · have h:=physicalHighRadiusLog n δ (physicalMomentumRadius z) hδ hz
      rw [ENNReal.ofReal_mul (sq_nonneg _)]
      let R:=ENNReal.ofReal (physicalMomentumRadius z)^2
      let M:=actualFiberMass n (actualReferenceFiberOfSpectrum n hn g hg z)
      let E:=actualFiberEnergy n (actualReferenceFiberOfSpectrum n hn g hg z)
      calc
        _=ENNReal.ofReal ((Real.log (2+((n+1:ℕ):ℝ)/physicalMomentumRadius z))^2)*
          (ENNReal.ofReal ((physicalMomentumRadius z)^2)*M):=by unfold M;ring
        _≤C*(ENNReal.ofReal ((physicalMomentumRadius z)^2)*M):=mul_le_mul_right' (ENNReal.ofReal_le_ofReal h) _
        _≤C*(8*(n:ℝ≥0∞)*E):=mul_le_mul_left' (actualReferenceRadiusMass n hn g hg z) _
        _=_:=by unfold E;ring
    · exact zero_le _
  apply le_trans (lintegral_mono hpt)
  rw [lintegral_const_mul' _ _ (by unfold C;finiteness),actualReferenceEnergyDirectIntegral]
#print axioms actualReferenceRadiusMass
#print axioms actualHighParentRadiusLogEnergy
end
end ASEPTwoPin
