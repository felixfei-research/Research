import ASEPActualDegreeOnePinLogCompare
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
open Classical
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualDegreeOnePinDerivativeDual (W:C(UnitTorus2,ℂ)) (C:ℝ) (hC:0≤C)
    (hW:∀z,‖W z‖^2≤C*scalarTorusSymbol z) (u:JointOrbitSeq) (a:Site)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (hE:complexExchangeEnergy 2 g≠⊤):
    let v:=actualOneTupleLine (pinSlice a g) (pinSlice_l2 g a hg)
    ENNReal.ofReal (‖inner ℂ v (orbitWeightedSeqCLM u W)‖)≤
      (ENNReal.ofReal (9*C)*(∫⁻ z:UnitTorus2,ENNReal.ofReal (scalarTorusSymbol z*actualTransportLogWeight z*‖jointMomentumSpectrum u z‖^2)))^(1/2:ℝ)*
      ((2304000:ℝ≥0∞)*complexExchangeEnergy 2 g)^(1/2:ℝ):=by
  intro v
  let d:=orbitWeightedSeqCLM u W
  let X:=jointMomentumSpectrum u
  let Y:=jointMomentumSpectrum v
  let Z:=jointMomentumSpectrum d
  let A:=fun z:UnitTorus2=>ENNReal.ofReal (‖W z‖*actualOnePinGreenLog z*‖X z‖)
  let B:=fun z:UnitTorus2=>ENNReal.ofReal (√(actualOnePinGreenScale z)*‖Y z‖)
  have hlog:Measurable actualOnePinGreenLog:=by unfold actualOnePinGreenLog;exact (measurable_const.add (measurable_const.div scalarTorusSymbol_continuous.measurable)).log
  have hA:AEMeasurable A volume:=((W.continuous.norm.aemeasurable.mul hlog.aemeasurable).mul (Lp.memLp X).aestronglyMeasurable.aemeasurable.norm).ennreal_ofReal
  have hB:AEMeasurable B volume:=(actualOnePinGreenScale_measurable.aemeasurable.sqrt.mul (Lp.memLp Y).aestronglyMeasurable.aemeasurable.norm).ennreal_ofReal
  have hCS:=ENNReal.lintegral_mul_le_Lp_mul_Lq (volume:Measure UnitTorus2) (by norm_num [Real.holderConjugate_iff]:Real.HolderConjugate 2 2) hA hB
  have hAA(z:UnitTorus2):A z^(2:ℝ)=ENNReal.ofReal (‖W z‖^2*actualOnePinGreenLog z^2*‖X z‖^2):=by
    unfold A
    rw [ENNReal.rpow_two,←ENNReal.ofReal_pow (mul_nonneg (mul_nonneg (norm_nonneg _) (actualOnePinGreenLog_pos z).le) (norm_nonneg _)),mul_pow,mul_pow]
  have hscale (z:UnitTorus2):0≤actualOnePinGreenScale z:=by unfold actualOnePinGreenScale;split_ifs <;> positivity
  have hBB(z:UnitTorus2):B z^(2:ℝ)=ENNReal.ofReal (actualOnePinGreenScale z*‖Y z‖^2):=by
    unfold B
    rw [ENNReal.rpow_two,←ENNReal.ofReal_pow (by positivity),mul_pow,Real.sq_sqrt (hscale z)]
  simp_rw [hAA,hBB] at hCS
  have hinner:inner ℂ v d=inner ℂ Y Z:=(LinearIsometryEquiv.inner_map_map mFourierBasis.repr.symm v d).symm
  have hnorm:=enorm_integral_le_lintegral_enorm (μ:=volume) (fun z:UnitTorus2=>inner ℂ (Y z) (Z z))
  rw [←L2.inner_def,←hinner,←ofReal_norm] at hnorm
  have hspec:Z=continuousMultiplier volume id continuous_id W X:=by
    unfold Z d X jointMomentumSpectrum orbitWeightedSeqCLM continuousMultiplierCLM
    change mFourierBasis.repr.symm (mFourierBasis.repr _)=_
    rw [LinearIsometryEquiv.symm_apply_apply]
    rfl
  have hle:(∫⁻ z:UnitTorus2,‖inner ℂ (Y z) (Z z)‖ₑ)≤∫⁻ z:UnitTorus2,(A*B) z:=by
    apply lintegral_mono_ae
    rw [hspec]
    filter_upwards [continuousMultiplier_ae volume id continuous_id W X] with z hz
    rw [←ofReal_norm,RCLike.inner_apply,norm_mul,Complex.norm_conj,hz,id_eq,norm_mul,Pi.mul_apply]
    unfold A B
    by_cases he:0<scalarTorusSymbol z
    · rw [←ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (norm_nonneg _) (actualOnePinGreenLog_pos z).le) (norm_nonneg _))]
      apply ENNReal.ofReal_le_ofReal
      have hS:√(actualOnePinGreenScale z)=(actualOnePinGreenLog z)⁻¹:=by
        unfold actualOnePinGreenScale
        rw [if_pos he,Real.sqrt_inv,Real.sqrt_sq (actualOnePinGreenLog_pos z).le]
      rw [hS]
      have hL:actualOnePinGreenLog z≠0:=(actualOnePinGreenLog_pos z).ne'
      apply le_of_eq
      field_simp
      <;> ring
    · have hE0:scalarTorusSymbol z=0:=le_antisymm (le_of_not_gt he) (scalarTorusSymbol_nonneg _)
      have hh:=hW z
      rw [hE0,mul_zero] at hh
      have hW0:‖W z‖=0:=by nlinarith [norm_nonneg (W z)]
      simp [hW0]
  apply hnorm.trans
  apply hle.trans
  apply hCS.trans
  apply mul_le_mul'
  · apply ENNReal.rpow_le_rpow _ (by norm_num:0≤(1/2:ℝ))
    rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro z
    change ENNReal.ofReal (‖W z‖^2*actualOnePinGreenLog z^2*‖X z‖^2)≤ENNReal.ofReal (9*C)*ENNReal.ofReal (scalarTorusSymbol z*actualTransportLogWeight z*‖jointMomentumSpectrum u z‖^2)
    rw [←ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    by_cases he:0<scalarTorusSymbol z
    · have hL:=actualOnePinGreenLogCompare z he
      calc
        _≤(C*scalarTorusSymbol z)*(9*actualTransportLogWeight z)*‖X z‖^2:=by
          exact mul_le_mul_of_nonneg_right (mul_le_mul (hW z) hL (by positivity) (by positivity)) (sq_nonneg _)
        _=_:=by ring
    · have hz:scalarTorusSymbol z=0:=le_antisymm (le_of_not_gt he) (scalarTorusSymbol_nonneg _)
      have hh:=hW z
      rw [hz,mul_zero] at hh
      have hW0:‖W z‖=0:=by nlinarith [norm_nonneg (W z)]
      simp [hz,hW0]
  · apply ENNReal.rpow_le_rpow _ (by norm_num:0≤(1/2:ℝ))
    exact actualDegreeOnePinTraceGreen a g hg hE

#print axioms actualDegreeOnePinDerivativeDual
end
end ASEPTwoPin
