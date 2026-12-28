import ASEPActualFreeBallExactMultiplier
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem lowRadiusLogSquare (n r δ:ℝ) (hn:0≤n) (hr:0<r) (hδ:0<δ) (hrδ:r≤δ):
    r^2*(Real.log (2+n/r))^2≤9*δ^2*(Real.log (2+n/δ))^2:=by
  let x:=r/δ
  let L:=Real.log (2+n/δ)
  have hx:0<x:=div_pos hr hδ
  have hx1:x≤1:=(div_le_one₀ hδ).2 hrδ
  have hL:1/2≤L:=by
    apply log_two_half.trans
    apply Real.log_le_log (by norm_num)
    linarith [show 0≤n/δ by positivity]
  have hbase:Real.log (2+n/r)≤L+Real.log x⁻¹:=by
    unfold L
    rw [←Real.log_mul (by positivity:2+n/δ≠0) (by positivity:x⁻¹≠0)]
    apply Real.log_le_log (by positivity)
    have he:(2+n/δ)*x⁻¹=2*x⁻¹+n/r:=by unfold x;field_simp
    rw [he]
    linarith [(one_le_inv₀ hx).2 hx1]
  have h1:=powerLogSmall 1 x (by norm_num) hx hx1
  rw [Real.rpow_one] at h1
  norm_num at h1
  have h2:=mul_le_mul_of_nonneg_left hbase hx.le
  rw [Real.log_inv] at h2
  have h3:x*Real.log (2+n/r)≤3*L:=by nlinarith [mul_le_mul_of_nonneg_right hx1 (show 0≤L by linarith)]
  have h4:r*Real.log (2+n/r)≤3*δ*L:=by
    have he:r=δ*x:=by unfold x;field_simp
    calc
      _=δ*(x*Real.log (2+n/r)):=by rw [he];ring
      _≤_:=by nlinarith only [mul_le_mul_of_nonneg_left h3 hδ.le]
  have hrL:0≤r*Real.log (2+n/r):=by
    apply mul_nonneg hr.le (Real.log_nonneg _)
    linarith [show 0≤n/r by positivity]
  have hs:0≤3*δ*L:=by positivity
  have hh:=(sq_le_sq₀ hrL hs).2 h4
  rw [mul_pow] at hh
  nlinarith

theorem actualLowParentRadiusGreen {m:ℕ} (δ:ℝ) (hδ:0<δ) (z:FreeTupleTorus m)
    (hrδ:physicalMomentumRadius (freeTotalMomentum z)≤δ):
    (physicalMomentumRadius (freeTotalMomentum z))^2≤
      (144*δ^2*(Real.log (2+((m+1:ℕ):ℝ)/δ))^2)*parentGreenScale z:=by
  let R:=physicalMomentumRadius (freeTotalMomentum z)
  by_cases hR:0<R
  · have hE:0<freeTupleSymbol z:= (div_pos (sq_pos_of_pos hR) (by positivity:0<4*((m+1:ℕ):ℝ))).trans_le (actualParentFreeSymbolGap m (m+1) (by omega) (by omega) z)
    have hGL:=parentGreenLog_radius z hR
    have hS: (parentGreenLog z)^2≤(4*parentRadiusLog z)^2:=
      (sq_le_sq₀ (parentGreenLog_pos z).le ((parentGreenLog_pos z).le.trans hGL)).2 hGL
    have hlow:=lowRadiusLogSquare ((m+1:ℕ):ℝ) R δ (by positivity) hR hδ hrδ
    have hh:=mul_le_mul_of_nonneg_left hS (sq_nonneg R)
    unfold parentGreenScale
    rw [if_pos hE]
    change R^2≤_*((parentGreenLog z)^2)⁻¹
    rw [←div_eq_mul_inv]
    apply (le_div_iff₀ (sq_pos_of_pos (parentGreenLog_pos z))).2
    unfold parentRadiusLog at hh
    change R^2*(parentGreenLog z)^2≤R^2*(4*Real.log (2+((m+1:ℕ):ℝ)/R))^2 at hh
    nlinarith
  · have h0:R=0:=le_antisymm (le_of_not_gt hR) (Real.sqrt_nonneg _)
    change R^2≤_
    rw [h0,zero_pow (by decide:2≠0)]
    exact mul_nonneg (by positivity) (parentGreenScale_nonneg _)

#print axioms lowRadiusLogSquare
#print axioms actualLowParentRadiusGreen
end
end ASEPTwoPin
