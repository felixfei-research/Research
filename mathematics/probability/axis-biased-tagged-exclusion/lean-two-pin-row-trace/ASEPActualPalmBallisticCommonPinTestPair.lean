import ASEPActualPalmBallisticWeightedTestEnergy
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

set_option maxHeartbeats 1500000 in
theorem actualBallisticCommonPinTestPairBound (n:ℕ) (hn:0<n) (lam t q α ρ:ℝ) (hlam:0<lam) (ht:1≤t) (hα:0≤α) (hq:3≤q)
    (v:Fin 2→ℝ) (a:Site) (u child:GlobalCloudL2):
    let x:ℝ:=(n:ℝ)+1
    let y:ℝ:=(n+1:ℕ)+1
    let w:=y^(-q)
    let H:=actualBallisticTestCloud (n+1) (by omega) lam t w α ρ hlam ht hα v child
    let Z:=actualDegreeBallisticZ (n+1) (by omega) lam t w α ρ 8 hlam ht v child
    let M:=ENNReal.ofReal (x⁻¹^3)*actualDegreeDriftLogMass n ρ v u
    ENNReal.ofReal (‖actualCommonPinDriftPair n ρ v a u H (actualReferenceVecL2 H)‖^2)≤
      (9216000:ℝ≥0∞)*ENNReal.ofReal (4*((actualBallisticDriftBound ρ v)^α)^2)*M*Z:=by
  intro x y w H Z M
  let K:ℝ≥0∞:=9216000
  let P:=‖actualCommonPinDriftPair n ρ v a u H (actualReferenceVecL2 H)‖
  have hx:0<x:=by unfold x;positivity
  have hxy:x≤y:=by unfold x y;push_cast;linarith
  have h:=actualCommonPinWeightedSquare n ρ v a u H (actualReferenceVecL2 H) (actualPalmReferenceEnergyFinite (n+1) H)
  change ENNReal.ofReal ((x⁻¹^3*P)^2)≤K*M*complexExchangeEnergy (n+1) H at h
  have hcancel:ENNReal.ofReal (x^6)*ENNReal.ofReal ((x⁻¹^3*P)^2)=ENNReal.ofReal (P^2):=by
    rw [←ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  have hE:=actualBallisticWeightedTestEnergyBound (n+1) (by omega) lam t q α ρ 6 hlam ht hα (by norm_num;exact hq) v child
  change ENNReal.ofReal (y^6)*complexExchangeEnergy (n+1) H≤ENNReal.ofReal (4*((actualBallisticDriftBound ρ v)^α)^2)*Z at hE
  rw [←hcancel]
  apply (mul_le_mul_left' h _).trans
  calc
    _=K*M*(ENNReal.ofReal (x^6)*complexExchangeEnergy (n+1) H):=by ac_rfl
    _≤K*M*(ENNReal.ofReal (y^6)*complexExchangeEnergy (n+1) H):=by
      exact mul_le_mul_left' (mul_le_mul_right' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hx.le hxy _)) _) _
    _≤K*M*(ENNReal.ofReal (4*((actualBallisticDriftBound ρ v)^α)^2)*Z):=mul_le_mul_left' hE _
    _=_:=by unfold K;ac_rfl

#print axioms actualBallisticCommonPinTestPairBound
end
end ASEPTwoPin
