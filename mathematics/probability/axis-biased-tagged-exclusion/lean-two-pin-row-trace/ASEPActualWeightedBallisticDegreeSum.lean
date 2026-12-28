import ASEPActualBallisticDegreeCoefficients
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
set_option maxHeartbeats 2000000

def ballisticLowCoeff (β c γ q s T:ℝ) (n:ℕ):ℝ:=
  ((n:ℝ)+1)^q*Real.sqrt (T*((n:ℝ)+1))*s^β*
      (ballisticDegreeRadius c γ n)^(β/2)*lowDriftLogConstant β (n+1)

theorem ballisticLowCoeff_tsum (β c γ q s T:ℝ)
    (hβ:0<β) (hc:0<c) (hγ:0<γ) (hs:0≤s) (hT:0≤T):
    (∑'n:ℕ,ENNReal.ofReal (ballisticLowCoeff β c γ q s T n))≠⊤:=by
  have h:=ballisticLowCoefficientSummable β c γ q s T hβ hc hγ hs hT
  unfold ballisticLowCoeff
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun _=>by unfold ballisticDegreeRadius lowDriftLogConstant;positivity) h]
  exact ENNReal.ofReal_ne_top

theorem ballisticHighDegreeCoeff (c γ s:ℝ) (hc:0<c) (hγ:γ≤1) (n:ℕ):
    ENNReal.ofReal (((n:ℝ)+1)⁻¹^3) *
      ENNReal.ofReal ((Real.pi^2/2)*(n:ℝ)*s^2*(Real.log (2+((n+1:ℕ):ℝ)/ballisticDegreeRadius c γ n))^2)≤
      ENNReal.ofReal ((Real.pi^2/2)*s^2*(2+c)^2):=by
  let x:ℝ:=(n:ℝ)+1
  have hx:1≤x:=by unfold x;linarith [show 0≤(n:ℝ) by positivity]
  have hx0:0<x:=by linarith
  let L:=Real.log (2+((n+1:ℕ):ℝ)/ballisticDegreeRadius c γ n)
  have hL:0≤L:=by unfold L;apply Real.log_nonneg;have:=div_nonneg (by positivity:0≤((n+1:ℕ):ℝ)) (ballisticDegreeRadius_pos c γ n).le;linarith
  have hLL:L^2≤((2+c)*x)^2:=(sq_le_sq₀ hL (by positivity)).2 (ballisticHighLogDegree c γ hc hγ n)
  rw [←ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  change x⁻¹^3*((Real.pi^2/2)*(n:ℝ)*s^2*L^2)≤_
  calc
    _≤x⁻¹^3*((Real.pi^2/2)*x*s^2*((2+c)*x)^2):=by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      gcongr
      unfold x;linarith
    _=_:=by field_simp

#print axioms ballisticLowCoeff_tsum
#print axioms ballisticHighDegreeCoeff
end
end ASEPTwoPin
