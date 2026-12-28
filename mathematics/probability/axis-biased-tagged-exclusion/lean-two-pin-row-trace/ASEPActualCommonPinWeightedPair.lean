import ASEPActualBallisticYoung
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
set_option maxHeartbeats 2000000

def actualCommonPinDriftPair (n:ℕ) (ρ:ℝ) (v:Fin 2→ℝ) (a:Site)
    (u:FiberPairLp) (child:Finset Site→ℂ) (hc:Summable fun B=>‖child B‖^2):ℂ:=
  inner ℂ (freeTupleSpectrum (actualFreeTupleSeq n (pinSlice a child) (pinSlice_l2 child a hc)))
      (parentDriftLp n ρ v (freeTupleSpectrum (actualFreeTupleSeq n u (actualReferenceVecL2 u))))

theorem actualCommonPinWeightedSquare (n:ℕ) (ρ:ℝ) (v:Fin 2→ℝ) (a:Site)
    (u:FiberPairLp) (child:Finset Site→ℂ) (hc:Summable fun B=>‖child B‖^2)
    (hE:complexExchangeEnergy (n+1) child≠⊤):
    ENNReal.ofReal ((((n:ℝ)+1)⁻¹^3*‖actualCommonPinDriftPair n ρ v a u child hc‖)^2)≤
      (9216000:ℝ≥0∞)*(ENNReal.ofReal (((n:ℝ)+1)⁻¹^3)*actualDegreeDriftLogMass n ρ v u)*
        complexExchangeEnergy (n+1) child:=by
  let x:ℝ:=(n:ℝ)+1
  have hx:1≤x:=by unfold x;linarith [show 0≤(n:ℝ) by positivity]
  have hx0:0<x:=by linarith
  let W:=ENNReal.ofReal (x⁻¹^3)
  let N:=ENNReal.ofReal (x^2)
  let E:=complexExchangeEnergy (n+1) child
  let M:=actualDegreeDriftLogMass n ρ v u
  have h:=actualCommonPinRadiusPairing n ρ v a (freeTupleSpectrum (actualFreeTupleSeq n u (actualReferenceVecL2 u))) child hc hE
  change ENNReal.ofReal (‖actualCommonPinDriftPair n ρ v a u child hc‖^2)≤M*(16*((n+1:ℕ):ℝ≥0∞)*16*(36000*((n+1:ℕ):ℝ≥0∞)*E)) at h
  have hN:N=((n+1:ℕ):ℝ≥0∞)^2:=by
    unfold N x
    rw [ENNReal.ofReal_pow (by positivity)]
    have hcast:((n:ℝ)+1)=((n+1:ℕ):ℝ):=by push_cast;ring
    rw [hcast,ENNReal.ofReal_natCast]
  have hh:M*(16*((n+1:ℕ):ℝ≥0∞)*16*(36000*((n+1:ℕ):ℝ≥0∞)*E))=9216000*N*M*E:=by
    rw [hN]
    ring
  rw [hh] at h
  rw [mul_pow,ENNReal.ofReal_mul (sq_nonneg _)]
  change ENNReal.ofReal ((x⁻¹^3)^2)*ENNReal.ofReal (‖actualCommonPinDriftPair n ρ v a u child hc‖^2)≤_
  have hW:ENNReal.ofReal ((x⁻¹^3)^2)*N≤W:=by
    rw [←ENNReal.ofReal_mul (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hix:x⁻¹≤1:=inv_le_one_of_one_le₀ hx
    have hxid:(x⁻¹^3)^2*x^2=x⁻¹^4:=by field_simp
    rw [hxid,pow_succ]
    exact mul_le_of_le_one_right (by positivity) hix
  apply (mul_le_mul_left' h _).trans
  have he:ENNReal.ofReal ((x⁻¹^3)^2)*(9216000*N*M*E)=9216000*(ENNReal.ofReal ((x⁻¹^3)^2)*N)*M*E:=by ac_rfl
  rw [he]
  simpa only [mul_assoc] using mul_le_mul_right' (mul_le_mul_left' (mul_le_mul_right' hW M) (9216000:ℝ≥0∞)) E

#print axioms actualCommonPinWeightedSquare
end
end ASEPTwoPin
