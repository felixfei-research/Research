import ASEPActualPinSeparatedIntegral
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

def driftSpeed (ρ:ℝ) (v:Fin 2→ℝ):ℝ:=|ρ| *(∑ j:Fin 2,|v j|)
theorem driftSpeed_nonneg (ρ:ℝ) (v:Fin 2→ℝ):0≤driftSpeed ρ v:=mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _=>abs_nonneg _)

theorem actualSeparatedCommonPairing (m:ℕ) (δ:ℝ) (hδ:0<δ) (hδ1:δ≤1) (ρ:ℝ) (v:Fin 2→ℝ) (a:Site)
    (f:FreeTupleL2 m) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (hE:complexExchangeEnergy (m+1) g≠⊤)
    (hhigh:∀ᵐ z:FreeTupleTorus m ∂volume,physicalMomentumRadius (freeTotalMomentum z)<2*δ→f z=0):
    let u:=actualPhysicalBallProjection (m+1) (by omega) δ g hg
    let G:=freeTupleSpectrum (actualFreeTupleSeq m (pinSlice a u) (pinSlice_l2 u a (actualPhysicalBallL2 (m+1) (by omega) δ g hg)))
    ENNReal.ofReal (‖inner ℂ G (parentDriftLp m ρ v f)‖^2)≤
      ENNReal.ofReal ((driftSpeed ρ v)^2)*(∫⁻ z:FreeTupleTorus m,ENNReal.ofReal (‖f z‖^2))*
       (((m+1:ℕ):ℝ≥0∞)*ENNReal.ofReal (80*δ^2*Real.log (2+((m+1:ℕ):ℝ)/δ))*((36000*((m+1:ℕ):ℝ≥0∞))*complexExchangeEnergy (m+1) g)):=by
  intro u G
  let A:=fun z:FreeTupleTorus m=>ENNReal.ofReal (driftSpeed ρ v*‖f z‖)
  let B:=fun z:FreeTupleTorus m=>ENNReal.ofReal (√(separatedParentScale δ z)*‖G z‖)
  have hA:AEMeasurable A volume:=(aemeasurable_const.mul (Lp.memLp f).aestronglyMeasurable.aemeasurable.norm).ennreal_ofReal
  have hB:AEMeasurable B volume:=((separatedParentScale_measurable m δ).aemeasurable.sqrt.mul (Lp.memLp G).aestronglyMeasurable.aemeasurable.norm).ennreal_ofReal
  have hCS:=ENNReal.lintegral_mul_le_Lp_mul_Lq (volume:Measure (FreeTupleTorus m))
    (by norm_num [Real.holderConjugate_iff]:Real.HolderConjugate 2 2) hA hB
  have hAA(z:FreeTupleTorus m):A z^(2:ℝ)=ENNReal.ofReal ((driftSpeed ρ v)^2*‖f z‖^2):=by
    unfold A
    rw [ENNReal.rpow_two,←ENNReal.ofReal_pow (mul_nonneg (driftSpeed_nonneg ρ v) (norm_nonneg _)),mul_pow]
  have hBB(z:FreeTupleTorus m):B z^(2:ℝ)=ENNReal.ofReal (separatedParentScale δ z*‖G z‖^2):=by
    unfold B
    rw [ENNReal.rpow_two,←ENNReal.ofReal_pow (by positivity),mul_pow,Real.sq_sqrt (separatedParentScale_nonneg δ z)]
  simp_rw [hAA,hBB] at hCS
  have hnorm:=ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm (μ:=volume)
    (fun z:FreeTupleTorus m=>inner ℂ (G z) (parentDriftLp m ρ v f z)))
  rw [←L2.inner_def,ofReal_integral_norm_eq_lintegral_enorm (L2.integrable_inner G _)] at hnorm
  have hle:(∫⁻ z:FreeTupleTorus m,‖inner ℂ (G z) (parentDriftLp m ρ v f z)‖ₑ)≤∫⁻ z:FreeTupleTorus m,(A*B) z:=by
    apply lintegral_mono_ae
    filter_upwards [parentDriftLp_ae m ρ v f,hhigh] with z hz hhz
    rw [←ofReal_norm,RCLike.inner_apply,norm_mul,Complex.norm_conj,hz,norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,Pi.mul_apply]
    unfold A B
    by_cases h:2*δ≤physicalMomentumRadius (freeTotalMomentum z)
    · rw [←ENNReal.ofReal_mul (mul_nonneg (driftSpeed_nonneg ρ v) (norm_nonneg _))]
      apply ENNReal.ofReal_le_ofReal
      unfold separatedParentScale
      rw [if_pos h,Real.sqrt_sq (show 0≤physicalMomentumRadius (freeTotalMomentum z) from Real.sqrt_nonneg _)]
      have hd:=parentDriftMultiplier_radius m ρ v z
      change |parentDriftMultiplier ρ v z|≤driftSpeed ρ v*physicalMomentumRadius (freeTotalMomentum z) at hd
      have hh:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd (norm_nonneg (f z))) (norm_nonneg (G z))
      nlinarith
    · rw [hhz (lt_of_not_ge h)];simp
  have h:=ENNReal.rpow_le_rpow (hnorm.trans (hle.trans hCS)) (by norm_num:0≤(2:ℝ))
  rw [ENNReal.rpow_two,←ENNReal.ofReal_pow (norm_nonneg _),ENNReal.mul_rpow_of_nonneg _ _ (by norm_num:0≤(2:ℝ)),←ENNReal.rpow_mul,←ENNReal.rpow_mul] at h
  norm_num at h
  rw [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]
  apply h.trans
  simp_rw [ENNReal.ofReal_mul (sq_nonneg (driftSpeed ρ v))]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_left' (actualPinSeparatedIntegral m δ hδ hδ1 a g hg hE) _

theorem actualFreeSpectrumMass (m:ℕ) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    (∫⁻ z:FreeTupleTorus m,ENNReal.ofReal (‖freeTupleSpectrum (actualFreeTupleSeq m g hg) z‖^2))=homogeneousSqMass m g:=by
  rw [freeSpectrumNormIntegral]
  exact freeTupleExtensionMass m g

theorem actualHighProjectionMassBound (m:ℕ) (hm:0<m) (δ:ℝ) (hδ:0<δ) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    ENNReal.ofReal (δ^2)*homogeneousSqMass m (actualPhysicalHighProjection m hm δ g hg)≤
      (32*(m:ℝ≥0∞))*complexExchangeEnergy m g:=by
  let u:=actualPhysicalHighProjection m hm δ g hg
  let hu:=actualPhysicalHighProjectionL2 m hm δ g hg
  have h:=actualHighBandMass m hm u hu δ hδ
    (actualHighBandMassSupport m hm u hu δ (actualPhysicalHighProjection_support m hm δ g hg))
  apply h.trans
  apply (mul_le_mul_left' (actualHighProjectionEnergyBound m hm δ g hg) _).trans
  ring_nf
  exact le_refl (_:ℝ≥0∞)

#print axioms actualSeparatedCommonPairing
#print axioms actualHighProjectionMassBound
end
end ASEPTwoPin
