import ASEPActualPinGreenWeightedIntegral
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

def parentDriftMultiplier {m:ℕ} (ρ:ℝ) (v:Fin 2→ℝ) (z:FreeTupleTorus m):ℝ:=
  ρ*∑ j:Fin 2,v j*Real.sin (actualPrincipalCoord (freeTotalMomentum z j))

theorem principalSin_continuous:Continuous (fun z:UnitAddCircle=>Real.sin (actualPrincipalCoord z)):=by
  have he (z:UnitAddCircle):(fourier 1 z).im=Real.sin (actualPrincipalCoord z):=by
    have h:fourier 1 z=Complex.exp ((actualPrincipalCoord z:ℂ)*Complex.I):=by
      rw [←unitToMomentum_fourier 1 z,←actualPrincipalCoord_rep z,fourier_coe_apply]
      push_cast
      congr 1
      field_simp [Real.pi_ne_zero]
    rw [h,Complex.exp_im]
    simp
  simp_rw [←he]
  exact Complex.continuous_im.comp (fourier 1:C(UnitAddCircle,ℂ)).continuous

theorem parentDriftMultiplier_continuous (m:ℕ) (ρ:ℝ) (v:Fin 2→ℝ):Continuous (parentDriftMultiplier (m:=m) ρ v):=by
  unfold parentDriftMultiplier
  apply continuous_const.mul
  exact continuous_finset_sum _ fun j _=>continuous_const.mul (principalSin_continuous.comp ((continuous_apply j).comp (freeTotalMomentum_continuous m)))

theorem parentDriftMultiplier_radius (m:ℕ) (ρ:ℝ) (v:Fin 2→ℝ) (z:FreeTupleTorus m):
    |parentDriftMultiplier ρ v z|≤|ρ| *(∑ j:Fin 2,|v j|) *physicalMomentumRadius (freeTotalMomentum z):=by
  unfold parentDriftMultiplier
  rw [abs_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum;intro j hj
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply Real.abs_sin_le_abs.trans
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).1
  rw [sq_abs,Real.sq_sqrt (by positivity)]
  fin_cases j
  · change (actualPrincipalCoord (freeTotalMomentum z 0))^2≤(actualPrincipalCoord (freeTotalMomentum z 0))^2+(actualPrincipalCoord (freeTotalMomentum z 1))^2
    nlinarith [sq_nonneg (actualPrincipalCoord (freeTotalMomentum z 1))]
  · change (actualPrincipalCoord (freeTotalMomentum z 1))^2≤(actualPrincipalCoord (freeTotalMomentum z 0))^2+(actualPrincipalCoord (freeTotalMomentum z 1))^2
    nlinarith [sq_nonneg (actualPrincipalCoord (freeTotalMomentum z 0))]

theorem parentDriftMultiplier_zero (m:ℕ) (ρ:ℝ) (v:Fin 2→ℝ) (z:FreeTupleTorus m) (h:¬0<freeTupleSymbol z):
    parentDriftMultiplier ρ v z=0:=by
  have h0:freeTupleSymbol z=0:=le_antisymm (le_of_not_gt h) (by unfold freeTupleSymbol;positivity)
  have hg:=actualParentFreeSymbolGap m (m+1) (by omega) (by omega) z
  rw [h0] at hg
  have hR:physicalMomentumRadius (freeTotalMomentum z)=0:=by
    have hpos:0<4*((m+1:ℕ):ℝ):=by positivity
    have hh:physicalMomentumRadius (freeTotalMomentum z)^2≤0:=(div_le_iff₀ hpos).mp hg |>.trans (by simp)
    nlinarith [sq_nonneg (physicalMomentumRadius (freeTotalMomentum z))]
  have hD:=parentDriftMultiplier_radius m ρ v z
  rw [hR,mul_zero] at hD
  exact abs_eq_zero.mp (le_antisymm hD (abs_nonneg _))

#print axioms parentDriftMultiplier_continuous
#print axioms parentDriftMultiplier_radius
#print axioms parentDriftMultiplier_zero
end
end ASEPTwoPin
