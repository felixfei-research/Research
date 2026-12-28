import ASEPActualDegreeOneBulkTraceBound
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
open Classical
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualDegreeOneBulkRaisingDual (v:Site) (hv:v≠(0,0)) (hvN:neighbor (0,0) v)
    (u:JointOrbitSeq) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (hE:complexExchangeEnergy 2 g≠⊤):
    ENNReal.ofReal (‖actualBulkPhysicalPairing 1 v (actualDegreeOneCloudCoeff u) g‖)≤
      (8800:ℝ≥0∞)^(1/2:ℝ)*
      (∫⁻ z:UnitTorus2,ENNReal.ofReal (scalarTorusSymbol z*Real.log (2+2/physicalMomentumRadius z)*‖jointMomentumSpectrum u z‖^2))^(1/2:ℝ)*
      (complexExchangeEnergy 2 g)^(1/2:ℝ):=by
  let f:=actualDegreeOneCloudCoeff u
  let hf:=actualDegreeOneCloudCoeff_summable u
  have hfE:complexExchangeEnergy 1 f≠⊤:=by
    apply ne_top_of_le_ne_top _ (actualReferenceEnergy_le_mass 1 f)
    apply ENNReal.mul_ne_top (by norm_num)
    unfold homogeneousSqMass
    apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hf]
    apply ENNReal.tsum_le_tsum
    intro B;split_ifs <;> simp [f]
  rw [actualBulkPhysicalDirectIntegral 1 (by omega) v hv hvN f g hf hg hfE,ofReal_norm]
  apply (enorm_integral_le_lintegral_enorm _).trans
  let F:=fun z:UnitTorus2=>actualReferenceFiberOfSpectrum 1 (by omega) f hf z
  let G:=fun z:UnitTorus2=>actualReferenceFiberOfSpectrum 2 (by omega) g hg z
  let A:=fun z:UnitTorus2=>ENNReal.ofReal (scalarTorusSymbol z*Real.log (2+2/physicalMomentumRadius z)*‖jointMomentumSpectrum u z‖^2)
  let B:=fun z:UnitTorus2=>actualFiberEnergy 2 (G z)
  let R:=fun z:UnitTorus2=>A z^(1/2:ℝ)
  let S:=fun z:UnitTorus2=>B z^(1/2:ℝ)
  have hA:AEMeasurable A volume:=(((scalarTorusSymbol_continuous.measurable.mul ((measurable_const.add (measurable_const.div physicalMomentumRadius_continuous.measurable)).log)).aemeasurable.mul
      ((Lp.memLp (jointMomentumSpectrum u)).aestronglyMeasurable.aemeasurable.norm.pow_const 2)).ennreal_ofReal)
  have hB:AEMeasurable B volume:=actualReferenceFiberEnergy_measurable 2 (by omega) g hg
  have hR:AEMeasurable R volume:=hA.pow_const _
  have hS:AEMeasurable S volume:=hB.pow_const _
  have hCS:=ENNReal.lintegral_mul_le_Lp_mul_Lq (volume:Measure UnitTorus2) (by norm_num [Real.holderConjugate_iff]:Real.HolderConjugate 2 2) hR hS
  have hR2(z:UnitTorus2):R z^(2:ℝ)=A z:=by unfold R;rw [←ENNReal.rpow_mul];norm_num
  have hS2(z:UnitTorus2):S z^(2:ℝ)=B z:=by unfold S;rw [←ENNReal.rpow_mul];norm_num
  simp_rw [hR2,hS2] at hCS
  have hh:(∫⁻ z:UnitTorus2,‖actualBulkFiberPair 1 v (F z) (G z)‖ₑ)≤
      ∫⁻ z:UnitTorus2,(8800:ℝ≥0∞)^(1/2:ℝ)*(R*S) z:=by
    apply lintegral_mono_ae
    filter_upwards [actualDegreeOneFiberLine u (0,0),actualDegreeOneFiberLine u v,actualDegreeOneChildTraceLog g hg hE v hv] with z h0 hv' hG
    change F z {(0,0)}=mFourier (-(actualPalmSiteIndex (0,0))) z*jointMomentumSpectrum u z at h0
    change F z {v}=mFourier (-(actualPalmSiteIndex v)) z*jointMomentumSpectrum u z at hv'
    rw [actualDegreeOneBulkFiberPairExact v hv,h0,hv']
    have hz0:actualPalmSiteIndex (0,0)=0:=by funext i;fin_cases i <;> rfl
    rw [hz0,neg_zero,mFourier_zero,ContinuousMap.one_apply,one_mul]
    rw [show jointMomentumSpectrum u z-mFourier (-(actualPalmSiteIndex v)) z*jointMomentumSpectrum u z=(1-mFourier (-(actualPalmSiteIndex v)) z)*jointMomentumSpectrum u z by ring]
    have hsq:ENNReal.ofReal (‖star (G z {(0,0),v})*((1-mFourier (-(actualPalmSiteIndex v)) z)*jointMomentumSpectrum u z)‖^2)≤
        (8800:ℝ≥0∞)*A z*B z:=by
      rw [norm_mul,norm_star,norm_mul,mul_pow,mul_pow,ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_mul (sq_nonneg _)]
      change ENNReal.ofReal (‖G z {(0,0),v}‖^2)*(ENNReal.ofReal (‖1-mFourier (-(actualPalmSiteIndex v)) z‖^2)*ENNReal.ofReal (‖jointMomentumSpectrum u z‖^2))≤_
      have hlog:0≤Real.log (2+2/physicalMomentumRadius z):=Real.log_nonneg (by have h:0≤2/physicalMomentumRadius z:=div_nonneg (by norm_num) (by unfold physicalMomentumRadius;positivity);linarith)
      have he:=ofReal_le_ofReal (actualDegreeOneNeighborSymbolBound v hvN z)
      apply (mul_le_mul' hG (mul_le_mul_right' he _)).trans_eq
      unfold A B
      rw [ENNReal.ofReal_mul (by norm_num:0≤(8800:ℝ)),ENNReal.ofReal_mul (mul_nonneg (scalarTorusSymbol_nonneg z) hlog),ENNReal.ofReal_mul (scalarTorusSymbol_nonneg z),ENNReal.ofReal_ofNat]
      change _=8800* (ENNReal.ofReal (scalarTorusSymbol z)*ENNReal.ofReal (Real.log (2+2/physicalMomentumRadius z))*ENNReal.ofReal (‖jointMomentumSpectrum u z‖^2))*actualFiberEnergy 2 (G z)
      ring
    have hr:=ENNReal.rpow_le_rpow hsq (by norm_num:0≤(1/2:ℝ))
    rw [ENNReal.ofReal_pow (norm_nonneg _)] at hr
    have hpow (t:ℝ≥0∞): (t^2)^(1/2:ℝ)=t:=by rw [←ENNReal.rpow_natCast,←ENNReal.rpow_mul];norm_num
    rw [hpow,ofReal_norm,ENNReal.mul_rpow_of_nonneg _ _ (by norm_num:0≤(1/2:ℝ)),ENNReal.mul_rpow_of_nonneg _ _ (by norm_num:0≤(1/2:ℝ))] at hr
    simpa only [R,S,Pi.mul_apply,mul_assoc] using hr
  rw [lintegral_const_mul' _ _ (by finiteness)] at hh
  apply hh.trans
  have hb:(∫⁻ z,B z)=complexExchangeEnergy 2 g:=actualReferenceEnergyDirectIntegral 2 (by omega) g hg
  rw [←hb]
  simpa only [A,mul_assoc] using mul_le_mul_left' hCS ((8800:ℝ≥0∞)^(1/2:ℝ))

#print axioms actualDegreeOneBulkRaisingDual
end
end ASEPTwoPin
