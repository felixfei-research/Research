import ASEPActualAdjointWeightedPinRadius
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

def lowDriftLogConstant (β:ℝ) (n:ℕ):ℝ :=
  (8:ℝ)^(β/2)*(2+8*((β/4)⁻¹)^2)*(Real.log (2+(n:ℝ)))^2

theorem radiusPowerLogDisk (β n r δ:ℝ) (hβ:0<β) (hn:0≤n) (hr:0<r) (hr8:r≤8) (hrδ:r≤δ):
    r^β*(Real.log (2+n/r))^2≤δ^(β/2)*((8:ℝ)^(β/2)*(2+8*((β/4)⁻¹)^2)*(Real.log (2+n))^2):=by
  have h:=radiusPowerLogUniform (β/4) n r (by positivity) hn hr hr8
  rw [show 2*(β/4)=β/2 by ring] at h
  have hd:=Real.rpow_le_rpow hr.le hrδ (by positivity:0≤β/2)
  rw [show r^β=(r^(β/2))*(r^(β/2)) by rw [←Real.rpow_add hr];congr 1;ring]
  -- subsequent exponents were untouched after the occurrence-specific rewrite
  calc
    _≤δ^(β/2)*(r^(β/2)*(Real.log (2+n/r))^2):=by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hd (by positivity)
    _≤_:=by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (hr.le.trans hrδ) _)
      exact h

theorem actualCommonLowDriftLogGain (m:ℕ) (ρ:ℝ) (v:Fin 2→ℝ)
    (β δ:ℝ) (hβ:0<β) (hδ:0≤δ) (z:FreeTupleTorus m)
    (hrδ:physicalMomentumRadius (freeTotalMomentum z)≤δ):
    |parentDriftMultiplier ρ v z|^β*(parentRadiusLog z)^2≤
      ((|ρ| *(∑ j:Fin 2,|v j|))^β)*δ^(β/2)*lowDriftLogConstant β (m+1):=by
  let R:=physicalMomentumRadius (freeTotalMomentum z)
  let s:=|ρ| *(∑ j:Fin 2,|v j|)
  have hs:0≤s:=by unfold s;positivity
  have hD:=parentDriftMultiplier_radius m ρ v z
  change |parentDriftMultiplier ρ v z|≤s*R at hD
  by_cases hR:0<R
  · have hpow:=Real.rpow_le_rpow (abs_nonneg (parentDriftMultiplier ρ v z)) hD hβ.le
    rw [Real.mul_rpow hs hR.le] at hpow
    have h:=radiusPowerLogDisk β ((m+1:ℕ):ℝ) R δ hβ (by positivity) hR (actualPhysicalRadius_le_eight _) hrδ
    unfold lowDriftLogConstant
    change _≤s^β*δ^(β/2)*((8:ℝ)^(β/2)*(2+8*((β/4)⁻¹)^2)*(Real.log (2+((m+1:ℕ):ℝ)))^2)
    apply le_trans (mul_le_mul_of_nonneg_right hpow (sq_nonneg (parentRadiusLog z)))
    rw [mul_assoc]
    unfold parentRadiusLog
    change s^β*(R^β*(Real.log (2+((m+1:ℕ):ℝ)/R))^2)≤_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hs _)
  · have h0:R=0:=le_antisymm (le_of_not_gt hR) (Real.sqrt_nonneg _)
    rw [h0,mul_zero] at hD
    have hd:|parentDriftMultiplier ρ v z|=0:=le_antisymm hD (abs_nonneg _)
    rw [hd,Real.zero_rpow hβ.ne',zero_mul]
    unfold lowDriftLogConstant
    positivity

#print axioms actualCommonLowDriftLogGain
end
end ASEPTwoPin
