import ASEPActualPalmBallisticCutConveyorGlobal
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

def ballisticBulkLogConstant (α s:ℝ):ℝ:=8*s^(2*α)*(8:ℝ)^(2*α)*(2+8*(α⁻¹)^2)

theorem actualBallisticBulkLogWeight (n:ℕ) (α ρ:ℝ) (hα:0<α) (v:Fin 2→ℝ) (z:UnitTorus2) (hr:0<physicalMomentumRadius z):
    |actualReferenceFiberDrift ρ v z|^(2*α)*Real.log (2+((n+1:ℕ):ℝ)/physicalMomentumRadius z)≤
      ballisticBulkLogConstant α (driftSpeed ρ v)*((n+2:ℕ):ℝ)^2:=by
  let r:=physicalMomentumRadius z
  let s:=driftSpeed ρ v
  let N:ℝ:=(n+1:ℕ)
  let ell:=Real.log (2+N/r)
  let L:=Real.log (2+N)
  have hs:0≤s:=driftSpeed_nonneg _ _
  have hN:0≤N:=by unfold N;positivity
  have hL0:0≤L:=by unfold L;apply Real.log_nonneg;linarith
  have hell:1/2≤ell:=log_two_half.trans (Real.log_le_log (by norm_num) (by have hd:0≤N/r:=div_nonneg hN hr.le;linarith))
  have hell2:ell≤2*ell^2:=by nlinarith [mul_nonneg (show 0≤ell by linarith) (show 0≤2*ell-1 by linarith)]
  have hD:|actualReferenceFiberDrift ρ v z|≤s*r:=actualReferenceFiberDrift_radius ρ v z
  have hpow:|actualReferenceFiberDrift ρ v z|^(2*α)≤s^(2*α)*r^(2*α):=by
    have h:=Real.rpow_le_rpow (abs_nonneg _) hD (by positivity:0≤2*α)
    rwa [Real.mul_rpow hs hr.le] at h
  have hlog:=radiusPowerLogUniform α N r hα hN hr (actualPhysicalRadius_le_eight z)
  have hL: L≤2*(N+1):=by unfold L;linarith [Real.log_le_sub_one_of_pos (show 0<2+N by positivity)]
  have hL2:L^2≤4*(N+1)^2:=by have h:=(sq_le_sq₀ hL0 (by positivity)).mpr hL; nlinarith
  change |actualReferenceFiberDrift ρ v z|^(2*α)*ell≤_
  calc
    _≤(s^(2*α)*r^(2*α))*(2*ell^2):=mul_le_mul hpow hell2 (by linarith) (by positivity)
    _=2*s^(2*α)*(r^(2*α)*ell^2):=by ring
    _≤2*s^(2*α)*((8:ℝ)^(2*α)*(2+8*(α⁻¹)^2)*L^2):=mul_le_mul_of_nonneg_left hlog (by positivity)
    _≤2*s^(2*α)*((8:ℝ)^(2*α)*(2+8*(α⁻¹)^2)*(4*(N+1)^2)):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL2 (by positivity)) (by positivity)
    _=_:=by unfold ballisticBulkLogConstant N;push_cast;ring

#print axioms actualBallisticBulkLogWeight
end
end ASEPTwoPin
