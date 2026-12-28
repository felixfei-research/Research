import ASEPActualDegreeOneCloudFourierExact
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
open Classical
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualDegreeOneOrderTwoDual (W:C(UnitTorus2,ℂ)) (C:ℝ) (hC:0≤C)
    (hW:∀z,‖W z‖≤C*scalarTorusSymbol z) (u v:JointOrbitSeq):
    ENNReal.ofReal (‖inner ℂ v (orbitWeightedSeqCLM u W)‖)≤
      ENNReal.ofReal C*(∫⁻ z:UnitTorus2,ENNReal.ofReal (scalarTorusSymbol z*‖jointMomentumSpectrum u z‖^2))^(1/2:ℝ)*
        (∫⁻ z:UnitTorus2,ENNReal.ofReal (scalarTorusSymbol z*‖jointMomentumSpectrum v z‖^2))^(1/2:ℝ):=by
  let d:=orbitWeightedSeqCLM u W
  let X:=jointMomentumSpectrum u
  let Y:=jointMomentumSpectrum v
  let Z:=jointMomentumSpectrum d
  let A:=fun z:UnitTorus2=>ENNReal.ofReal (√(scalarTorusSymbol z)*‖X z‖)
  let B:=fun z:UnitTorus2=>ENNReal.ofReal (√(scalarTorusSymbol z)*‖Y z‖)
  have hn(z:UnitTorus2):0≤scalarTorusSymbol z:=scalarTorusSymbol_nonneg _
  have hA:AEMeasurable A volume:=(scalarTorusSymbol_continuous.measurable.aemeasurable.sqrt.mul (Lp.memLp X).aestronglyMeasurable.aemeasurable.norm).ennreal_ofReal
  have hB:AEMeasurable B volume:=(scalarTorusSymbol_continuous.measurable.aemeasurable.sqrt.mul (Lp.memLp Y).aestronglyMeasurable.aemeasurable.norm).ennreal_ofReal
  have hAB:=ENNReal.lintegral_mul_le_Lp_mul_Lq (volume:Measure UnitTorus2)
    (by norm_num [Real.holderConjugate_iff]:Real.HolderConjugate 2 2) hA hB
  have haa(z:UnitTorus2):A z^(2:ℝ)=ENNReal.ofReal (scalarTorusSymbol z*‖X z‖^2):=by
    unfold A;rw [ENNReal.rpow_two,←ENNReal.ofReal_pow (by positivity),mul_pow,Real.sq_sqrt (hn z)]
  have hbb(z:UnitTorus2):B z^(2:ℝ)=ENNReal.ofReal (scalarTorusSymbol z*‖Y z‖^2):=by
    unfold B;rw [ENNReal.rpow_two,←ENNReal.ofReal_pow (by positivity),mul_pow,Real.sq_sqrt (hn z)]
  simp_rw [haa,hbb] at hAB
  have hinner:inner ℂ v d=inner ℂ Y Z:=(LinearIsometryEquiv.inner_map_map mFourierBasis.repr.symm v d).symm
  have hnorm:=ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm (μ:=volume) (fun z:UnitTorus2=>inner ℂ (Y z) (Z z)))
  rw [←L2.inner_def,←hinner,ofReal_integral_norm_eq_lintegral_enorm (L2.integrable_inner Y Z)] at hnorm
  have hspec:Z=continuousMultiplier volume id continuous_id W X:=by
    unfold Z d X jointMomentumSpectrum orbitWeightedSeqCLM continuousMultiplierCLM
    change mFourierBasis.repr.symm (mFourierBasis.repr _)=_
    rw [LinearIsometryEquiv.symm_apply_apply]
    rfl
  have hle:(∫⁻ z:UnitTorus2,‖inner ℂ (Y z) (Z z)‖ₑ)≤∫⁻ z:UnitTorus2,ENNReal.ofReal C*(A*B) z:=by
    apply lintegral_mono_ae
    rw [hspec]
    filter_upwards [continuousMultiplier_ae volume id continuous_id W X] with z hz
    rw [←ofReal_norm,RCLike.inner_apply,norm_mul,Complex.norm_conj,hz,id_eq,norm_mul,Pi.mul_apply]
    unfold A B
    rw [←ENNReal.ofReal_mul (by positivity)]
    have he:(√(scalarTorusSymbol z)*‖X z‖)*(√(scalarTorusSymbol z)*‖Y z‖)=scalarTorusSymbol z*‖X z‖*‖Y z‖:=by
      calc
        _=(√(scalarTorusSymbol z))^2*‖X z‖*‖Y z‖:=by ring
        _=_:=by rw [Real.sq_sqrt (hn z)]
    rw [he,←ENNReal.ofReal_mul hC]
    apply ENNReal.ofReal_le_ofReal
    calc
      _≤(C*scalarTorusSymbol z)*‖X z‖*‖Y z‖:=by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hW z) (norm_nonneg _)) (norm_nonneg _)
      _=_:=by ring
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hle
  exact hnorm.trans (hle.trans (by simpa only [mul_assoc] using mul_le_mul_left' hAB (ENNReal.ofReal C)))

#print axioms actualDegreeOneOrderTwoDual
end
end ASEPTwoPin
