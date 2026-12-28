import ASEPActualReferencePhysicalBallistic
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualReferenceFiberDrift_radius (ρ:ℝ) (v:Fin 2→ℝ) (z:UnitTorus2):
    |actualReferenceFiberDrift ρ v z|≤|ρ| *(∑j:Fin 2,|v j|)*physicalMomentumRadius z:=by
  unfold actualReferenceFiberDrift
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
  · change (actualPrincipalCoord (z 0))^2≤(actualPrincipalCoord (z 0))^2+(actualPrincipalCoord (z 1))^2
    nlinarith [sq_nonneg (actualPrincipalCoord (z 1))]
  · change (actualPrincipalCoord (z 1))^2≤(actualPrincipalCoord (z 0))^2+(actualPrincipalCoord (z 1))^2
    nlinarith [sq_nonneg (actualPrincipalCoord (z 0))]

theorem actualReferenceFiberDrift_low_gain (n:ℕ) (ρ:ℝ) (v:Fin 2→ℝ)
    (β δ:ℝ) (hβ:0<β) (hδ:0≤δ) (z:UnitTorus2) (hrδ:physicalMomentumRadius z≤δ):
    |actualReferenceFiberDrift ρ v z|^β*(Real.log (2+((n+1:ℕ):ℝ)/physicalMomentumRadius z))^2≤
      ((|ρ| *(∑j:Fin 2,|v j|))^β)*δ^(β/2)*lowDriftLogConstant β (n+1):=by
  let R:=physicalMomentumRadius z
  let s:=|ρ| *(∑j:Fin 2,|v j|)
  have hs:0≤s:=by unfold s;positivity
  have hd:=actualReferenceFiberDrift_radius ρ v z
  change |actualReferenceFiberDrift ρ v z|≤s*R at hd
  by_cases hR:0<R
  · have hp:=Real.rpow_le_rpow (abs_nonneg _) hd hβ.le
    rw [Real.mul_rpow hs hR.le] at hp
    have h:=radiusPowerLogDisk β ((n+1:ℕ):ℝ) R δ hβ (by positivity) hR (actualPhysicalRadius_le_eight _) hrδ
    apply le_trans (mul_le_mul_of_nonneg_right hp (sq_nonneg _))
    rw [mul_assoc]
    unfold lowDriftLogConstant
    change s^β*(R^β*(Real.log (2+((n+1:ℕ):ℝ)/R))^2)≤s^β*δ^(β/2)*_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hs β)
  · have h0:R=0:=le_antisymm (le_of_not_gt hR) (Real.sqrt_nonneg _)
    rw [h0,mul_zero] at hd
    have hx:|actualReferenceFiberDrift ρ v z|=0:=le_antisymm hd (abs_nonneg _)
    rw [hx,Real.zero_rpow hβ.ne',zero_mul]
    unfold lowDriftLogConstant
    positivity

theorem actualReferencePhysicalBallisticLow (n:ℕ) (hn:0<n) (lam t w alpha ρ δ:ℝ)
    (hlam:0<lam) (ht:1≤t) (hw:0<w) (ha:0<alpha) (ha1:alpha<1) (hδ:0≤δ)
    (v:Fin 2→ℝ) (u:FiberPairLp):
    let inv:=actualReferenceResolventInverse n lam (t/2) hlam (by positivity) u
    let f:=fun z=>actualReferenceFiberOfSpectrum n hn u (actualReferenceVecL2 u) z
    let g:=fun z=>actualReferenceFiberOfSpectrum n hn inv (actualReferenceVecL2 inv) z
    ∀ᵐ z:UnitTorus2 ∂volume,physicalMomentumRadius z≤δ→
      let dual:=(actualReferenceFiberMassInner n (g z) (f z)).re
      let x:=|actualReferenceFiberDrift ρ v z|
      let ell:=Real.log (2+((n+1:ℕ):ℝ)/physicalMomentumRadius z)
      let Z:=w*x^(1+alpha)*Real.sqrt dual
      x^2*ell^2*(actualFiberMass n (f z)).toReal≤
        Real.sqrt t/w*(((|ρ| *(∑j:Fin 2,|v j|))^(1-alpha))*δ^((1-alpha)/2)*lowDriftLogConstant (1-alpha) (n+1))*
        Real.sqrt (actualReferenceFiberPaperEnergy n lam (f z))*Z:=by
  intro inv f g
  filter_upwards [actualReferencePhysicalBallistic n hn lam t w alpha ρ hlam ht hw ha ha1 v u] with z hz hrad
  intro dual x ell Z
  have hgain:=actualReferenceFiberDrift_low_gain n ρ v (1-alpha) δ (by linarith) hδ z hrad
  change x^(1-alpha)*ell^2≤_ at hgain
  have hz0:0≤Z:=by unfold Z x;positivity
  apply hz.2.trans
  rw [show Real.sqrt t/w*x^(1-alpha)*ell^2=Real.sqrt t/w*(x^(1-alpha)*ell^2) by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgain (by positivity)) (Real.sqrt_nonneg _)) hz0

#print axioms actualReferencePhysicalBallisticLow
end
end ASEPTwoPin
