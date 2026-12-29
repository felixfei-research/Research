import ASEPActualPalmBallisticBulkBothFiberTest
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem ballisticIntegralPairCauchy (K:ℝ≥0∞) (E Z:UnitTorus2→ℝ≥0∞) (P:UnitTorus2→ℂ)
    (hE:AEMeasurable E volume) (hZ:AEMeasurable Z volume)
    (h:∀ᵐ z:UnitTorus2 ∂volume,ENNReal.ofReal (‖P z‖^2)≤K*E z*Z z):
    ENNReal.ofReal (‖∫ z:UnitTorus2,P z‖^2)≤K*(∫⁻z:UnitTorus2,E z)*(∫⁻z:UnitTorus2,Z z):=by
  let F:=fun z=>E z^(1/2:ℝ)
  let G:=fun z=>Z z^(1/2:ℝ)
  have hf:AEMeasurable F volume:=hE.pow_const _
  have hg:AEMeasurable G volume:=hZ.pow_const _
  have hpoint:∀ᵐ z:UnitTorus2 ∂volume,‖P z‖ₑ≤K^(1/2:ℝ)*(F z*G z):=by
    filter_upwards [h] with z hz
    rw [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm] at hz
    have h2:=ENNReal.rpow_le_rpow hz (by norm_num:0≤(1/2:ℝ))
    rw [←ENNReal.rpow_two,←ENNReal.rpow_mul,show (2:ℝ)*(1/2)=1 by norm_num,ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg,ENNReal.mul_rpow_of_nonneg] at h2 <;> norm_num
    exact h2.trans_eq (by unfold F G;ring)
  have hlin:(∫⁻z:UnitTorus2,‖P z‖ₑ)≤K^(1/2:ℝ)*(∫⁻z:UnitTorus2,F z*G z):=by
    rw [←lintegral_const_mul'' _ (hf.mul hg)]
    exact lintegral_mono_ae hpoint
  have hCS:=ENNReal.lintegral_mul_le_Lp_mul_Lq volume (by norm_num [Real.holderConjugate_iff]:Real.HolderConjugate 2 2) hf hg
  have hf2(z:UnitTorus2):F z^(2:ℝ)=E z:=by unfold F;rw [←ENNReal.rpow_mul];norm_num
  have hg2(z:UnitTorus2):G z^(2:ℝ)=Z z:=by unfold G;rw [←ENNReal.rpow_mul];norm_num
  simp_rw [hf2,hg2] at hCS
  have hN:‖∫z:UnitTorus2,P z‖ₑ≤K^(1/2:ℝ)*(∫⁻z,E z)^(1/2:ℝ)*(∫⁻z,Z z)^(1/2:ℝ):=
    (enorm_integral_le_lintegral_enorm _).trans (hlin.trans (by rw [mul_assoc];exact mul_le_mul_left' hCS _))
  rw [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]
  apply (pow_le_pow_left' hN 2).trans_eq
  rw [mul_pow,mul_pow,←ENNReal.rpow_two,←ENNReal.rpow_two,←ENNReal.rpow_two,←ENNReal.rpow_mul,←ENNReal.rpow_mul,←ENNReal.rpow_mul]
  norm_num

#print axioms ballisticIntegralPairCauchy
end
end ASEPTwoPin
