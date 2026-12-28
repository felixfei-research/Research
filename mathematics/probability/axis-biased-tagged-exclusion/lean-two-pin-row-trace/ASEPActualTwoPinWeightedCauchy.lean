import ASEPActualTwoPinLowScalarKernel
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem twoPinWeightedCauchy (μ₀:Measure (UnitTorus2×UnitTorus2)) (s:Set (UnitTorus2×UnitTorus2)) (a:UnitTorus2×UnitTorus2→ℂ) (w:UnitTorus2×UnitTorus2→ℝ)
    (ha:Integrable a (μ₀.restrict s))
    (hw:AEMeasurable w (μ₀.restrict s)) (hwpos:∀ q,0<w q):
    ENNReal.ofReal (‖∫ q:UnitTorus2×UnitTorus2 in s,a q ∂μ₀‖^2)≤
      (∫⁻ q:UnitTorus2×UnitTorus2 in s,ENNReal.ofReal (w q*‖a q‖^2) ∂μ₀)*
      (∫⁻ q:UnitTorus2×UnitTorus2 in s,ENNReal.ofReal ((w q)⁻¹) ∂μ₀):=by
  let μ:Measure (UnitTorus2×UnitTorus2):=μ₀.restrict s
  let A:=fun q:UnitTorus2×UnitTorus2=>ENNReal.ofReal (√(w q)*‖a q‖)
  let B:=fun q:UnitTorus2×UnitTorus2=>ENNReal.ofReal ((√(w q))⁻¹)
  have hA:AEMeasurable A μ:=(hw.sqrt.mul ha.aestronglyMeasurable.aemeasurable.norm).ennreal_ofReal
  have hB:AEMeasurable B μ:=hw.sqrt.inv.ennreal_ofReal
  have hc:=ENNReal.lintegral_mul_le_Lp_mul_Lq μ (by norm_num [Real.holderConjugate_iff]:Real.HolderConjugate 2 2) hA hB
  have hab (q:UnitTorus2×UnitTorus2):(A*B) q=ENNReal.ofReal ‖a q‖:=by
    unfold A B;rw [Pi.mul_apply,←ENNReal.ofReal_mul (by positivity),mul_comm (√(w q)) _,mul_assoc,mul_inv_cancel₀ ((Real.sqrt_ne_zero').2 (hwpos q)),mul_one]
  have haa (q:UnitTorus2×UnitTorus2):A q^(2:ℝ)=ENNReal.ofReal (w q*‖a q‖^2):=by
    unfold A;rw [ENNReal.rpow_two,←ENNReal.ofReal_pow (by positivity),mul_pow,Real.sq_sqrt (hwpos q).le]
  have hbb (q:UnitTorus2×UnitTorus2):B q^(2:ℝ)=ENNReal.ofReal ((w q)⁻¹):=by
    unfold B;rw [ENNReal.rpow_two,←ENNReal.ofReal_pow (by positivity),inv_pow,Real.sq_sqrt (hwpos q).le]
  simp_rw [hab,haa,hbb] at hc
  have hnorm:=ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm (μ:=μ) a)
  rw [ofReal_integral_norm_eq_lintegral_enorm ha] at hnorm
  simp_rw [←ofReal_norm] at hnorm
  have h:=ENNReal.rpow_le_rpow (hnorm.trans hc) (by norm_num:0≤(2:ℝ))
  rw [ENNReal.rpow_two,←ENNReal.ofReal_pow (norm_nonneg _),ENNReal.mul_rpow_of_nonneg _ _ (by norm_num:0≤(2:ℝ)),
    ←ENNReal.rpow_mul,←ENNReal.rpow_mul] at h
  norm_num at h
  rw [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]
  exact h

#print axioms twoPinWeightedCauchy
end
end ASEPTwoPin
