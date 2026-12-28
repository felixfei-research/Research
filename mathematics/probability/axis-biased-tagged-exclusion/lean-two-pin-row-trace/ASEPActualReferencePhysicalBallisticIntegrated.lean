import ASEPActualReferencePhysicalDualEnergy
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
set_option maxHeartbeats 1200000

theorem actualReferenceFiberDrift_continuous (ρ:ℝ) (v:Fin 2→ℝ):Continuous (actualReferenceFiberDrift ρ v):=by
  unfold actualReferenceFiberDrift
  apply continuous_const.mul
  exact continuous_finset_sum _ (fun j _=>continuous_const.mul (principalSin_continuous.comp (continuous_apply j)))

theorem actualReferencePhysicalBallisticIntegratedLow (n:ℕ) (hn:0<n) (lam t w alpha ρ δ:ℝ)
    (hlam:0<lam) (ht:1≤t) (hw:0<w) (ha:0<alpha) (ha1:alpha<1) (hδ:0≤δ)
    (v:Fin 2→ℝ) (u:FiberPairLp):
    let inv:=actualReferenceResolventInverse n lam (t/2) hlam (by positivity) u
    let f:=fun z=>actualReferenceFiberOfSpectrum n hn u (actualReferenceVecL2 u) z
    let g:=fun z=>actualReferenceFiberOfSpectrum n hn inv (actualReferenceVecL2 inv) z
    let x:=fun z=>|actualReferenceFiberDrift ρ v z|
    let ell:=fun z=>Real.log (2+((n+1:ℕ):ℝ)/physicalMomentumRadius z)
    let A:=fun z=>actualReferenceFiberPaperEnergy n lam (f z)
    let Z:=fun z=>w*(x z)^(1+alpha)*Real.sqrt (actualReferenceFiberAuxEnergy n lam t (g z))
    let μ:Measure UnitTorus2:=volume.restrict {z|physicalMomentumRadius z≤δ}
    (∫⁻ z:UnitTorus2,ENNReal.ofReal ((x z)^2*(ell z)^2*(actualFiberMass n (f z)).toReal) ∂μ)≤
      ENNReal.ofReal (Real.sqrt t/w*(((|ρ| * ∑j:Fin 2,|v j|)^(1-alpha))*δ^((1-alpha)/2)*lowDriftLogConstant (1-alpha) (n+1))) *
      (∫⁻ z:UnitTorus2,ENNReal.ofReal (A z) ∂μ)^(1/2:ℝ) *
      (∫⁻ z:UnitTorus2,ENNReal.ofReal ((Z z)^2) ∂μ)^(1/2:ℝ):=by
  intro inv f g x ell A Z μ
  let K:=Real.sqrt t/w*(((|ρ| * ∑j:Fin 2,|v j|)^(1-alpha))*δ^((1-alpha)/2)*lowDriftLogConstant (1-alpha) (n+1))
  have hK:0≤K:=by unfold K lowDriftLogConstant;positivity
  have hA:∀z,0≤A z:=by intro z;unfold A actualReferenceFiberPaperEnergy;positivity
  have hZ:∀z,0≤Z z:=by intro z;unfold Z x;positivity
  let AA:=fun z=>ENNReal.ofReal (Real.sqrt (A z))
  let ZZ:=fun z=>ENNReal.ofReal (Z z)
  have hAm:AEMeasurable A volume:=by
    unfold A actualReferenceFiberPaperEnergy
    exact (aemeasurable_const.mul (actualReferenceFiberMass_measurable n hn u (actualReferenceVecL2 u)).ennreal_toReal).add
      (aemeasurable_const.mul (actualReferenceFiberEnergy_measurable n hn u (actualReferenceVecL2 u)).ennreal_toReal)
  have hGm:AEMeasurable (fun z=>actualReferenceFiberAuxEnergy n lam t (g z)) volume:=by
    unfold actualReferenceFiberAuxEnergy
    exact (aemeasurable_const.mul (actualReferenceFiberMass_measurable n hn inv (actualReferenceVecL2 inv)).ennreal_toReal).add
      (aemeasurable_const.mul (actualReferenceFiberEnergy_measurable n hn inv (actualReferenceVecL2 inv)).ennreal_toReal)
  have hZm:AEMeasurable Z volume:=by
    unfold Z x
    exact (aemeasurable_const.mul ((actualReferenceFiberDrift_continuous ρ v).abs.measurable.aemeasurable.pow aemeasurable_const)).mul hGm.sqrt
  have hAA:AEMeasurable AA μ:=hAm.sqrt.ennreal_ofReal.restrict
  have hZZ:AEMeasurable ZZ μ:=hZm.ennreal_ofReal.restrict
  have hdisk:MeasurableSet {z:UnitTorus2|physicalMomentumRadius z≤δ}:=measurableSet_le physicalMomentumRadius_continuous.measurable measurable_const
  have hm:∀ᵐ z:UnitTorus2 ∂μ,physicalMomentumRadius z≤δ:=ae_restrict_mem hdisk
  have hb:∀ᵐ z:UnitTorus2 ∂μ,(x z)^2*(ell z)^2*(actualFiberMass n (f z)).toReal≤K*Real.sqrt (A z)*Z z:=by
    have h1:=ae_restrict_of_ae (s:={z:UnitTorus2|physicalMomentumRadius z≤δ}) (actualReferencePhysicalBallisticLow n hn lam t w alpha ρ δ hlam ht hw ha ha1 hδ v u)
    have h2:=ae_restrict_of_ae (s:={z:UnitTorus2|physicalMomentumRadius z≤δ}) (actualReferencePhysicalDualEnergy n hn lam t hlam ht u)
    filter_upwards [h1,h2,hm] with z h₁ h₂ hz
    have h:=h₁ hz
    change (actualReferenceFiberMassInner n (g z) (f z)).re=actualReferenceFiberAuxEnergy n lam t (g z) at h₂
    change (x z)^2*(ell z)^2*(actualFiberMass n (f z)).toReal≤K*Real.sqrt (A z)*(w*(x z)^(1+alpha)*Real.sqrt ((actualReferenceFiberMassInner n (g z) (f z)).re)) at h
    rw [h₂] at h
    exact h
  have hlin:(∫⁻ z:UnitTorus2,ENNReal.ofReal ((x z)^2*(ell z)^2*(actualFiberMass n (f z)).toReal) ∂μ)≤
      ENNReal.ofReal K*(∫⁻ z:UnitTorus2,(AA*ZZ) z ∂μ):=by
    rw [←lintegral_const_mul' (ENNReal.ofReal K) (AA*ZZ) ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [hb] with z hz
    change ENNReal.ofReal _≤ENNReal.ofReal K*(ENNReal.ofReal (Real.sqrt (A z))*ENNReal.ofReal (Z z))
    rw [←ENNReal.ofReal_mul (Real.sqrt_nonneg _),←ENNReal.ofReal_mul hK]
    exact ENNReal.ofReal_le_ofReal (by linarith only [hz,show K*(Real.sqrt (A z)*Z z)=K*Real.sqrt (A z)*Z z by ring])
  have hCS:=ENNReal.lintegral_mul_le_Lp_mul_Lq μ (by norm_num [Real.holderConjugate_iff]:Real.HolderConjugate 2 2) hAA hZZ
  have haa (z:UnitTorus2):AA z^(2:ℝ)=ENNReal.ofReal (A z):=by
    unfold AA;rw [ENNReal.rpow_two,←ENNReal.ofReal_pow (Real.sqrt_nonneg _),Real.sq_sqrt (hA z)]
  have hzz (z:UnitTorus2):ZZ z^(2:ℝ)=ENNReal.ofReal ((Z z)^2):=by
    unfold ZZ;rw [ENNReal.rpow_two,←ENNReal.ofReal_pow (hZ z)]
  simp_rw [haa,hzz] at hCS
  change _≤ENNReal.ofReal K*(∫⁻ z:UnitTorus2,ENNReal.ofReal (A z) ∂μ)^(1/2:ℝ)*(∫⁻ z:UnitTorus2,ENNReal.ofReal ((Z z)^2) ∂μ)^(1/2:ℝ)
  exact hlin.trans (by rw [mul_assoc];exact mul_le_mul_left' hCS (ENNReal.ofReal K))

#print axioms actualReferencePhysicalBallisticIntegratedLow
end
end ASEPTwoPin
