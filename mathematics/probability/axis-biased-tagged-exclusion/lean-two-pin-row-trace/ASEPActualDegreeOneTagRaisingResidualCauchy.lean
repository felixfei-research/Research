import ASEPActualDegreeOneTagRaisingDual
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
open Classical
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualTaggedCorrectorWeightedPairError (lam mu ρ:ℝ) (p:Fin 4→ℝ) (k:Fin 2) (z:UnitTorus2):
    ENNReal.ofReal (scalarTorusSymbol z*actualTransportLogWeight z*
      ‖actualDegreeOneTransportCorrector lam ρ (actualPalmTaggedVelocity p) (actualPalmTaggedFourierSource ρ p k) z-
        actualDegreeOneTransportCorrector mu ρ (actualPalmTaggedVelocity p) (actualPalmTaggedFourierSource ρ p k) z‖^2)≤
      2*(actualTaggedCorrectorWeightedError lam ρ p k z+actualTaggedCorrectorWeightedError mu ρ p k z):=by
  let a:=actualDegreeOneTransportCorrector lam ρ (actualPalmTaggedVelocity p) (actualPalmTaggedFourierSource ρ p k) z
  let b:=actualDegreeOneTransportCorrector mu ρ (actualPalmTaggedVelocity p) (actualPalmTaggedFourierSource ρ p k) z
  let c:=actualDegreeOneTransportCorrector 0 ρ (actualPalmTaggedVelocity p) (actualPalmTaggedFourierSource ρ p k) z
  let W:=scalarTorusSymbol z*actualTransportLogWeight z
  have hW:0≤W:=mul_nonneg (scalarTorusSymbol_nonneg _) (by unfold actualTransportLogWeight;positivity)
  have htri:‖a-b‖^2≤2*(‖a-c‖^2+‖b-c‖^2):=by
    have h:=norm_add_le (a-c) (c-b)
    rw [show a-c+(c-b)=a-b by ring,norm_sub_rev c b] at h
    have hh:‖a-b‖^2≤(‖a-c‖+‖b-c‖)^2:=(sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h
    nlinarith [sq_nonneg (‖a-c‖-‖b-c‖)]
  change ENNReal.ofReal (W*‖a-b‖^2)≤2*(ENNReal.ofReal (W*‖a-c‖^2)+ENNReal.ofReal (W*‖b-c‖^2))
  rw [←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_ofNat (n:=2),←ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ))]
  apply ENNReal.ofReal_le_ofReal
  calc
    _≤W*(2*(‖a-c‖^2+‖b-c‖^2)):=mul_le_mul_of_nonneg_left htri hW
    _=_:=by ring

theorem actualPalmTaggedCorrectorWeightedPairBound (lam mu ρ:ℝ) (hlam:0<lam) (hmu:0<mu) (p:Fin 4→ℝ) (k:Fin 2):
    (∫⁻ z:UnitTorus2,ENNReal.ofReal (scalarTorusSymbol z*actualTransportLogWeight z*
      ‖jointMomentumSpectrum (actualPalmTaggedCorrectorSequence lam ρ hlam p k-actualPalmTaggedCorrectorSequence mu ρ hmu p k) z‖^2))≤
    2*((∫⁻ z,actualTaggedCorrectorWeightedError lam ρ p k z)+(∫⁻ z,actualTaggedCorrectorWeightedError mu ρ p k z)):=by
  let u:=actualPalmTaggedCorrectorSequence lam ρ hlam p k
  let w:=actualPalmTaggedCorrectorSequence mu ρ hmu p k
  have hAE:∀ᵐ z:UnitTorus2 ∂volume,
    jointMomentumSpectrum (u-w) z=actualDegreeOneTransportCorrector lam ρ (actualPalmTaggedVelocity p) (actualPalmTaggedFourierSource ρ p k) z-
      actualDegreeOneTransportCorrector mu ρ (actualPalmTaggedVelocity p) (actualPalmTaggedFourierSource ρ p k) z:=by
    have h:jointMomentumSpectrum (u-w)=jointMomentumSpectrum u-jointMomentumSpectrum w:=by unfold jointMomentumSpectrum;exact map_sub _ _ _
    rw [h]
    filter_upwards [Lp.coeFn_sub (jointMomentumSpectrum u) (jointMomentumSpectrum w),actualPalmTaggedCorrectorSequenceSpectrum lam ρ hlam p k,actualPalmTaggedCorrectorSequenceSpectrum mu ρ hmu p k] with z hz hu hw
    simpa [Pi.sub_apply] using hz.trans (congrArg₂ (·-·) hu hw)
  have h:(∫⁻ z:UnitTorus2,ENNReal.ofReal (scalarTorusSymbol z*actualTransportLogWeight z*‖jointMomentumSpectrum (u-w) z‖^2))≤
    ∫⁻ z:UnitTorus2,2*(actualTaggedCorrectorWeightedError lam ρ p k z+actualTaggedCorrectorWeightedError mu ρ p k z):=by
    apply lintegral_mono_ae
    filter_upwards [hAE] with z hz
    rw [hz]
    exact actualTaggedCorrectorWeightedPairError lam mu ρ p k z
  rw [lintegral_const_mul' _ _ (by norm_num),lintegral_add_left (actualTaggedCorrectorWeightedError_measurable _ _ _ _)] at h
  exact h

theorem actualPalmTaggedRaisingResidualPairBound (lam mu ρ:ℝ) (hlam:0<lam) (hmu:0<mu) (p:Fin 4→ℝ) (k:Fin 2)
    (j:TaggedShiftKind) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (hcard:∀B,B.card≠2→g B=0)
    (hgE:complexExchangeEnergy 2 g≠⊤):
    let W:=(∫⁻ z,actualTaggedCorrectorWeightedError lam ρ p k z)+(∫⁻ z,actualTaggedCorrectorWeightedError mu ρ p k z)
    ENNReal.ofReal (‖actualDegreeOneTagRaisingPair ρ j (actualPalmTaggedCorrectorSequence lam ρ hlam p k-
      actualPalmTaggedCorrectorSequence mu ρ hmu p k) g‖)≤
    ENNReal.ofReal (Real.sqrt (ρ*(1-ρ)))*
      (((18:ℝ≥0∞)*W)^(1/2:ℝ)*((2304000:ℝ≥0∞)*complexExchangeEnergy 2 g)^(1/2:ℝ)+
        (960*W*complexExchangeEnergy 2 g)^(1/2:ℝ)):=by
  intro W
  let u:=actualPalmTaggedCorrectorSequence lam ρ hlam p k-actualPalmTaggedCorrectorSequence mu ρ hmu p k
  let f:=actualDegreeOneCloudCoeff u
  have hf:=actualDegreeOneCloudCoeff_summable u
  have hfE:complexExchangeEnergy 1 f≠⊤:=by
    apply ne_top_of_le_ne_top _ (actualReferenceEnergy_le_mass 1 f)
    apply ENNReal.mul_ne_top (by norm_num)
    unfold homogeneousSqMass
    apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hf]
    apply ENNReal.tsum_le_tsum
    intro B;split_ifs <;> simp [f]
  apply (actualDegreeOneTagRaisingDual ρ j u g hg hcard hfE hgE).trans
  apply mul_le_mul_left'
  apply add_le_add
  · apply mul_le_mul_right'
    apply ENNReal.rpow_le_rpow _ (by norm_num:0≤(1/2:ℝ))
    apply (mul_le_mul_left' (actualPalmTaggedCorrectorWeightedPairBound lam mu ρ hlam hmu p k) 9).trans_eq
    ring
  · apply ENNReal.rpow_le_rpow _ (by norm_num:0≤(1/2:ℝ))
    apply mul_le_mul_right'
    apply (mul_le_mul_left' (actualPalmTaggedCorrectorReferencePairBound lam mu ρ hlam hmu p k) 120).trans_eq
    ring

#print axioms actualTaggedCorrectorWeightedPairError
#print axioms actualPalmTaggedCorrectorWeightedPairBound
#print axioms actualPalmTaggedRaisingResidualPairBound
end
end ASEPTwoPin
