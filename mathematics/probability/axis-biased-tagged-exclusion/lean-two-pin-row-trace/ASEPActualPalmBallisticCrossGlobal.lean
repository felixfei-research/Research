import ASEPActualPalmBallisticCrossInverseFiber
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

set_option maxHeartbeats 1800000 in
theorem actualBallisticCrossGlobal (n:ℕ) (hn:0<n) (lam t w α ρ:ℝ) (hlam:0<lam) (ht:1≤t) (hα:0≤α)
    (v:Fin 2→ℝ) (u b:GlobalCloudL2):
    let H:=actualBallisticTestCloud n hn lam t w α ρ hlam ht hα v u
    let D:=actualPalmMergedOrdinaryDriftCloud ρ v H
    let Z:=fun f:GlobalCloudL2=>actualDegreeBallisticZ n hn lam t w α ρ 8 hlam ht v f
    ENNReal.ofReal (‖inner ℂ D b‖)≤(Z u)^(1/2:ℝ)*(Z b)^(1/2:ℝ):=by
  intro H D Z
  let U:=actualReferenceResolventInverse n lam (t/2) hlam (by positivity) u
  let V:=actualReferenceResolventInverse n lam (t/2) hlam (by positivity) b
  let g:=fun z:UnitTorus2=>actualReferenceFiberOfSpectrum n hn U (actualReferenceVecL2 U) z
  let h:=fun z:UnitTorus2=>actualReferenceFiberOfSpectrum n hn V (actualReferenceVecL2 V) z
  let f:=fun z:UnitTorus2=>actualReferenceFiberOfSpectrum n hn b (actualReferenceVecL2 b) z
  let d:=actualReferenceFiberDrift ρ v
  let Ψ:=fun z:UnitTorus2=>w*|d z|^α
  let A:=fun z:UnitTorus2=>ENNReal.ofReal (|d z| * |Ψ z| *Real.sqrt (actualReferenceFiberAuxEnergy n lam t (g z)))
  let B:=fun z:UnitTorus2=>ENNReal.ofReal (|d z| * |Ψ z| *Real.sqrt (actualReferenceFiberAuxEnergy n lam t (h z)))
  have hD:∀C,C.card≠n→D C=0:=actualPalmMergedSpatialHomogeneous n ρ v H (actualBallisticTestHomogeneous n hn lam t w α ρ hlam ht hα v u)
  rw [actualReferenceFiberMassInnerIntegral n hn D b hD]
  have hI:(∫⁻z:UnitTorus2, ‖actualReferenceFiberMassInner n (actualReferenceFiberOfSpectrum n hn D (actualReferenceVecL2 D) z) (f z)‖ₑ)≤
      ∫⁻z:UnitTorus2,A z*B z:=by
    apply lintegral_mono_ae
    filter_upwards [actualBallisticTestCloudFiber n hn lam t w α ρ hlam ht hα v u,
      actualReferenceFiberMergedDrift n hn ρ v H, actualReferenceCrossInverseFiberCauchy n hn lam t hlam ht u b] with z hz hDz hC
    have hDE:actualReferenceFiberOfSpectrum n hn D (actualReferenceVecL2 D) z=(fun C=>(((d z)^2*(Ψ z)^2:ℝ):ℂ)*g z C):=by
      funext C
      change actualReferenceFiberOfSpectrum n hn (actualPalmMergedOrdinaryDriftCloud ρ v H) _ z C=_
      rw [hDz C,hz C]
      change Complex.I*(d z:ℂ)*(-Complex.I*((d z*(Ψ z)^2:ℝ):ℂ)*g z C)=_
      push_cast
      ring_nf; simp [Complex.I_sq]
    rw [hDE]
    have hF:actualReferenceFiberMassInner n (fun C=>(((d z)^2*(Ψ z)^2:ℝ):ℂ)*g z C) (f z)=
        (((d z)^2*(Ψ z)^2:ℝ):ℂ)*actualReferenceFiberMassInner n (g z) (f z):=by
      have hf:f z=(fun C=>1*f z C):=by funext C;simp
      rw [hf,actualReferenceFiberMassInnerScales]
      simp only [Complex.star_def,Complex.conj_ofReal,mul_one]
      congr 1
      simp
    rw [hF,←ofReal_norm,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    unfold A B
    rw [←ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    apply (mul_le_mul_of_nonneg_left hC (by positivity)).trans_eq
    rw [show (d z)^2=|d z|^2 by rw [sq_abs],show (Ψ z)^2=|Ψ z|^2 by rw [sq_abs]]
    ring
  have hGm:AEMeasurable (fun z=>actualReferenceFiberAuxEnergy n lam t (g z)) volume:=by
    unfold g actualReferenceFiberAuxEnergy
    exact (aemeasurable_const.mul (actualReferenceFiberMass_measurable n hn U (actualReferenceVecL2 U)).ennreal_toReal).add
      (aemeasurable_const.mul (actualReferenceFiberEnergy_measurable n hn U (actualReferenceVecL2 U)).ennreal_toReal)
  have hHm:AEMeasurable (fun z=>actualReferenceFiberAuxEnergy n lam t (h z)) volume:=by
    unfold h actualReferenceFiberAuxEnergy
    exact (aemeasurable_const.mul (actualReferenceFiberMass_measurable n hn V (actualReferenceVecL2 V)).ennreal_toReal).add
      (aemeasurable_const.mul (actualReferenceFiberEnergy_measurable n hn V (actualReferenceVecL2 V)).ennreal_toReal)
  have hd:Measurable (fun z:UnitTorus2=>d z):= (actualReferenceFiberDrift_continuous ρ v).measurable
  have hdabs:Measurable (fun z:UnitTorus2=>|d z|):=by simpa only [Real.norm_eq_abs] using hd.norm
  have hΨ:Measurable (fun z:UnitTorus2=>Ψ z):=measurable_const.mul (hdabs.pow_const _)
  have hpabs:Measurable (fun z:UnitTorus2=>|Ψ z|):=by simpa only [Real.norm_eq_abs] using hΨ.norm
  have hA:AEMeasurable A volume:=((hdabs.aemeasurable.mul hpabs.aemeasurable).mul hGm.sqrt).ennreal_ofReal
  have hB:AEMeasurable B volume:=((hdabs.aemeasurable.mul hpabs.aemeasurable).mul hHm.sqrt).ennreal_ofReal
  have hCS:=ENNReal.lintegral_mul_le_Lp_mul_Lq volume (by norm_num [Real.holderConjugate_iff]:Real.HolderConjugate 2 2) hA hB
  have hAA(z:UnitTorus2):A z^(2:ℝ)=ENNReal.ofReal ((d z)^2*(Ψ z)^2*actualReferenceFiberAuxEnergy n lam t (g z)):=by
    unfold A
    rw [ENNReal.rpow_two,←ENNReal.ofReal_pow (by positivity),mul_pow,mul_pow,sq_abs,sq_abs,Real.sq_sqrt (by unfold actualReferenceFiberAuxEnergy;positivity)]
  have hBB(z:UnitTorus2):B z^(2:ℝ)=ENNReal.ofReal ((d z)^2*(Ψ z)^2*actualReferenceFiberAuxEnergy n lam t (h z)):=by
    unfold B
    rw [ENNReal.rpow_two,←ENNReal.ofReal_pow (by positivity),mul_pow,mul_pow,sq_abs,sq_abs,Real.sq_sqrt (by unfold actualReferenceFiberAuxEnergy;positivity)]
  simp_rw [hAA,hBB] at hCS
  change (∫⁻z:UnitTorus2,A z*B z)≤(∫⁻z:UnitTorus2,ENNReal.ofReal ((d z)^2*(Ψ z)^2*actualReferenceFiberAuxEnergy n lam t (g z)))^(1/2:ℝ)*
    (∫⁻z:UnitTorus2,ENNReal.ofReal ((d z)^2*(Ψ z)^2*actualReferenceFiberAuxEnergy n lam t (h z)))^(1/2:ℝ) at hCS
  rw [←actualBallisticDegreeZFullExact n hn lam t w α ρ hlam ht hα v u,
    ←actualBallisticDegreeZFullExact n hn lam t w α ρ hlam ht hα v b] at hCS
  rw [ofReal_norm]
  exact (enorm_integral_le_lintegral_enorm _).trans (hI.trans hCS)

#print axioms actualBallisticCrossGlobal
end
end ASEPTwoPin
