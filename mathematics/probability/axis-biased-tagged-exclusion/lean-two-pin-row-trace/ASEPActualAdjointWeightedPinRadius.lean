import ASEPActualAdjointRadiusPowerLog
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

def adjointRadiusConstant (α:ℝ) (n:ℕ):ℝ :=
  16*(8:ℝ)^(2*α)*(2+8*(α⁻¹)^2)*(Real.log (2+(n:ℝ)))^2

theorem adjointRadiusConstant_nonneg α n : 0≤adjointRadiusConstant α n:=by
  unfold adjointRadiusConstant
  positivity

theorem actualAdjointRadiusGreenScale {m:ℕ} (α:ℝ) (hα:0<α) (z:FreeTupleTorus m):
    (physicalMomentumRadius (freeTotalMomentum z))^(2*α)≤adjointRadiusConstant α (m+1)*parentGreenScale z:=by
  let R:=physicalMomentumRadius (freeTotalMomentum z)
  by_cases hR:0<R
  · have hE:0<freeTupleSymbol z:= (div_pos (sq_pos_of_pos hR) (by positivity:0<4*((m+1:ℕ):ℝ))).trans_le (actualParentFreeSymbolGap m (m+1) (by omega) (by omega) z)
    have hGL:=parentGreenLog_radius z hR
    have hS: (parentGreenLog z)^2≤(4*parentRadiusLog z)^2:=
      (sq_le_sq₀ (parentGreenLog_pos z).le ((parentGreenLog_pos z).le.trans hGL)).2 hGL
    have hr:=radiusPowerLogUniform α ((m+1:ℕ):ℝ) R hα (by positivity) hR (actualPhysicalRadius_le_eight _)
    have hp:0≤R^(2*α):=Real.rpow_nonneg hR.le _
    have hh:=mul_le_mul_of_nonneg_left hS hp
    change R^(2*α)*(parentGreenLog z)^2≤R^(2*α)*(4*parentRadiusLog z)^2 at hh
    unfold parentGreenScale
    rw [if_pos hE]
    change R^(2*α)≤adjointRadiusConstant α (m+1)*((parentGreenLog z)^2)⁻¹
    rw [←div_eq_mul_inv]
    apply (le_div_iff₀ (sq_pos_of_pos (parentGreenLog_pos z))).2
    apply hh.trans
    unfold adjointRadiusConstant parentRadiusLog
    change R^(2*α)*(4*Real.log (2+((m+1:ℕ):ℝ)/R))^2≤_
    nlinarith
  · have h0:R=0:=le_antisymm (le_of_not_gt hR) (Real.sqrt_nonneg _)
    change R^(2*α)≤_
    rw [h0,Real.zero_rpow (by positivity:2*α≠0)]
    exact mul_nonneg (adjointRadiusConstant_nonneg _ _) (parentGreenScale_nonneg _)

theorem actualAdjointWeightedPinRadius (m:ℕ) (α:ℝ) (hα:0<α) (a:Site)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (hE:complexExchangeEnergy (m+1) g≠⊤):
    let G:=freeTupleSpectrum (actualFreeTupleSeq m (pinSlice a g) (pinSlice_l2 g a hg))
    (∫⁻ z:FreeTupleTorus m,ENNReal.ofReal ((physicalMomentumRadius (freeTotalMomentum z))^(2*α)*‖G z‖^2))≤
      ENNReal.ofReal (adjointRadiusConstant α (m+1))*
      ((m+1:ℕ)*16*((36000*((m+1:ℕ):ℝ≥0∞))*complexExchangeEnergy (m+1) g)):=by
  intro G
  apply le_trans _ (mul_le_mul_left' (actualPinGreenWeightedIntegral m a g hg hE) _)
  rw [←lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_mono
  intro z
  change ENNReal.ofReal ((physicalMomentumRadius (freeTotalMomentum z))^(2*α)*‖G z‖^2)≤ENNReal.ofReal (adjointRadiusConstant α (m+1))*ENNReal.ofReal (parentGreenScale z*‖G z‖^2)
  rw [←ENNReal.ofReal_mul (adjointRadiusConstant_nonneg _ _)]
  apply ENNReal.ofReal_le_ofReal
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (actualAdjointRadiusGreenScale α hα z) (sq_nonneg _)

#print axioms actualAdjointRadiusGreenScale
#print axioms actualAdjointWeightedPinRadius
end
end ASEPTwoPin
