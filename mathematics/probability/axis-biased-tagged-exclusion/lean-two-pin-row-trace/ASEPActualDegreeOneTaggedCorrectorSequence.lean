import ASEPActualDegreeOneTaggedTransportLimits
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
open Classical
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualDegreeOneTransportDenominator_ne_zero (lam ρ:ℝ) (hlam:0<lam) (v:Fin 2→ℝ) (z:UnitTorus2):
    actualDegreeOneTransportDenominator lam ρ v z≠0:=by
  intro h
  have hre:=congrArg Complex.re h
  simp [actualDegreeOneTransportDenominator,Complex.mul_re,Complex.sub_re] at hre
  have he:0≤scalarTorusSymbol z:=(mul_nonneg (by positivity) (sq_nonneg _)).trans (actualScalarSymbolRadiusBounds z).1
  linarith

def actualDegreeOneTransportMultiplierContinuous (lam ρ:ℝ) (hlam:0<lam) (v:Fin 2→ℝ):C(UnitTorus2,ℂ):=
  ⟨actualDegreeOneTransportMultiplier lam ρ v, by
    unfold actualDegreeOneTransportMultiplier
    apply Continuous.inv₀ _ (actualDegreeOneTransportDenominator_ne_zero lam ρ hlam v)
    unfold actualDegreeOneTransportDenominator
    exact (Complex.continuous_ofReal.comp (continuous_const.add scalarTorusSymbol_continuous)).sub
      (continuous_const.mul (Complex.continuous_ofReal.comp (actualReferenceFiberDrift_continuous ρ v)))⟩

def actualPalmTaggedCorrectorSequence (lam ρ:ℝ) (hlam:0<lam) (p:Fin 4→ℝ) (k:Fin 2):JointOrbitSeq:=
  orbitWeightedSeqCLM (actualPalmTaggedDriftSequence ρ p k) (actualDegreeOneTransportMultiplierContinuous lam ρ hlam (actualPalmTaggedVelocity p))

theorem actualPalmTaggedCorrectorSequenceSpectrum (lam ρ:ℝ) (hlam:0<lam) (p:Fin 4→ℝ) (k:Fin 2):
    (jointMomentumSpectrum (actualPalmTaggedCorrectorSequence lam ρ hlam p k):UnitTorus2→ℂ)=ᵐ[volume]
      actualDegreeOneTransportCorrector lam ρ (actualPalmTaggedVelocity p) (actualPalmTaggedFourierSource ρ p k):=by
  let F:=actualDegreeOneTransportMultiplierContinuous lam ρ hlam (actualPalmTaggedVelocity p)
  let u:=actualPalmTaggedDriftSequence ρ p k
  have h:jointMomentumSpectrum (actualPalmTaggedCorrectorSequence lam ρ hlam p k)=
      continuousMultiplier volume id continuous_id F (jointMomentumSpectrum u):=by
    unfold actualPalmTaggedCorrectorSequence jointMomentumSpectrum orbitWeightedSeqCLM continuousMultiplierCLM
    change mFourierBasis.repr.symm (mFourierBasis.repr _)=_
    rw [LinearIsometryEquiv.symm_apply_apply]
    rfl
  rw [h]
  filter_upwards [continuousMultiplier_ae volume id continuous_id F (jointMomentumSpectrum u),actualPalmTaggedDriftSequenceFourier ρ p k] with z hz hu
  rw [hz,id_eq]
  change F z*jointMomentumSpectrum u z=_
  rw [show jointMomentumSpectrum u z=actualPalmTaggedFourierSource ρ p k z from hu]
  rfl

theorem actualPalmTaggedCorrectorSequenceEquation (lam ρ:ℝ) (hlam:0<lam) (p:Fin 4→ℝ) (k:Fin 2):
    ∀ᵐ z:UnitTorus2 ∂volume,
      actualDegreeOneTransportDenominator lam ρ (actualPalmTaggedVelocity p) z*
        jointMomentumSpectrum (actualPalmTaggedCorrectorSequence lam ρ hlam p k) z=
        jointMomentumSpectrum (actualPalmTaggedDriftSequence ρ p k) z:=by
  filter_upwards [actualPalmTaggedCorrectorSequenceSpectrum lam ρ hlam p k,actualPalmTaggedDriftSequenceFourier ρ p k] with z hz hu
  rw [hz,hu]
  unfold actualDegreeOneTransportCorrector actualDegreeOneTransportMultiplier
  rw [←mul_assoc,mul_inv_cancel₀ (actualDegreeOneTransportDenominator_ne_zero lam ρ hlam _ z),one_mul]

theorem actualPalmTaggedCorrectorSequenceMass (lam ρ:ℝ) (hlam:0<lam) (p:Fin 4→ℝ) (k:Fin 2):
    ENNReal.ofReal (‖actualPalmTaggedCorrectorSequence lam ρ hlam p k‖^2)=
      ∫⁻ z:UnitTorus2,ENNReal.ofReal (‖actualDegreeOneTransportCorrector lam ρ (actualPalmTaggedVelocity p) (actualPalmTaggedFourierSource ρ p k) z‖^2):=by
  let u:=actualPalmTaggedCorrectorSequence lam ρ hlam p k
  have hu:Summable (fun x:Fin 2→ℤ=>‖u x‖^2):=by simpa using (lp.memℓp u).summable (by norm_num:0<(2:ℝ≥0∞).toReal)
  rw [show ‖actualPalmTaggedCorrectorSequence lam ρ hlam p k‖^2=∑'x:Fin 2→ℤ,‖u x‖^2 by
    simpa using lp.norm_rpow_eq_tsum (by norm_num:0<(2:ℝ≥0∞).toReal) u,ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hu,
    ←actualSpectrumNorm_lintegral u]
  apply lintegral_congr_ae
  filter_upwards [actualPalmTaggedCorrectorSequenceSpectrum lam ρ hlam p k] with z hz
  change ENNReal.ofReal (‖jointMomentumSpectrum u z‖^2)=_
  rw [hz]

#print axioms actualPalmTaggedCorrectorSequenceSpectrum
#print axioms actualPalmTaggedCorrectorSequenceEquation
#print axioms actualPalmTaggedCorrectorSequenceMass
end
end ASEPTwoPin
