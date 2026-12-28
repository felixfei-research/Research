import ASEPActualDegreeOneCloudFourierEnergy
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
open Classical
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

def actualTaggedCorrectorWeightedError (lam ρ:ℝ) (p:Fin 4→ℝ) (k:Fin 2) (z:UnitTorus2):ℝ≥0∞:=
  ENNReal.ofReal (scalarTorusSymbol z*actualTransportLogWeight z*
     ‖actualDegreeOneTransportCorrector lam ρ (actualPalmTaggedVelocity p) (actualPalmTaggedFourierSource ρ p k) z-
       actualDegreeOneTransportCorrector 0 ρ (actualPalmTaggedVelocity p) (actualPalmTaggedFourierSource ρ p k) z‖^2)

theorem actualTaggedCorrectorWeightedError_measurable (lam ρ:ℝ) (p:Fin 4→ℝ) (k:Fin 2):
    Measurable (actualTaggedCorrectorWeightedError lam ρ p k):=by
  have hF:Measurable (actualPalmTaggedFourierSource ρ p k):=by
    unfold actualPalmTaggedFourierSource
    exact Finset.measurable_sum _ (fun i _=>measurable_const.mul (mFourier _).continuous.measurable)
  have hw:Measurable actualTransportLogWeight:=by
    unfold actualTransportLogWeight
    exact measurable_const.add ((measurable_const.add (measurable_const.div physicalMomentumRadius_continuous.measurable)).log.pow_const 2)
  have hc (l:ℝ):Measurable (actualDegreeOneTransportCorrector l ρ (actualPalmTaggedVelocity p) (actualPalmTaggedFourierSource ρ p k)):=by
    unfold actualDegreeOneTransportCorrector
    exact (actualDegreeOneTransportMultiplier_measurable _ _ _).mul hF
  exact ((scalarTorusSymbol_continuous.measurable.mul hw).mul (((hc lam).sub (hc 0)).norm.pow_const 2)).ennreal_ofReal

theorem actualTaggedCorrectorPairError (lam mu ρ:ℝ) (p:Fin 4→ℝ) (k:Fin 2) (z:UnitTorus2):
    ENNReal.ofReal (scalarTorusSymbol z*
      ‖actualDegreeOneTransportCorrector lam ρ (actualPalmTaggedVelocity p) (actualPalmTaggedFourierSource ρ p k) z-
        actualDegreeOneTransportCorrector mu ρ (actualPalmTaggedVelocity p) (actualPalmTaggedFourierSource ρ p k) z‖^2)≤
      2*(actualTaggedCorrectorWeightedError lam ρ p k z+actualTaggedCorrectorWeightedError mu ρ p k z):=by
  let a:=actualDegreeOneTransportCorrector lam ρ (actualPalmTaggedVelocity p) (actualPalmTaggedFourierSource ρ p k) z
  let b:=actualDegreeOneTransportCorrector mu ρ (actualPalmTaggedVelocity p) (actualPalmTaggedFourierSource ρ p k) z
  let c:=actualDegreeOneTransportCorrector 0 ρ (actualPalmTaggedVelocity p) (actualPalmTaggedFourierSource ρ p k) z
  change ENNReal.ofReal (scalarTorusSymbol z*‖a-b‖^2)≤_
  have he:‖a-b‖^2≤2*(‖a-c‖^2+‖b-c‖^2):=by
    have h:=norm_add_le (a-c) (c-b)
    rw [show a-c+(c-b)=a-b by ring,norm_sub_rev c b] at h
    have hs:‖a-b‖^2≤(‖a-c‖+‖b-c‖)^2:=(sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h
    nlinarith [sq_nonneg (‖a-c‖-‖b-c‖)]
  have hW:1≤actualTransportLogWeight z:=by unfold actualTransportLogWeight; nlinarith [sq_nonneg (Real.log (2+2/physicalMomentumRadius z))]
  have hE:0≤scalarTorusSymbol z:=scalarTorusSymbol_nonneg _
  have hW':0≤actualTransportLogWeight z:=by linarith
  change _≤2*(ENNReal.ofReal (scalarTorusSymbol z*actualTransportLogWeight z*‖a-c‖^2)+ENNReal.ofReal (scalarTorusSymbol z*actualTransportLogWeight z*‖b-c‖^2))
  rw [←ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_ofNat (n:=2),←ofReal_mul (by norm_num:0≤(2:ℝ))]
  apply ofReal_le_ofReal
  have h1:scalarTorusSymbol z*‖a-c‖^2≤scalarTorusSymbol z*actualTransportLogWeight z*‖a-c‖^2:=by
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hE hW) (sq_nonneg _)
  have h2:scalarTorusSymbol z*‖b-c‖^2≤scalarTorusSymbol z*actualTransportLogWeight z*‖b-c‖^2:=by
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hE hW) (sq_nonneg _)
  calc
    scalarTorusSymbol z*‖a-b‖^2≤scalarTorusSymbol z*(2*(‖a-c‖^2+‖b-c‖^2)):=mul_le_mul_of_nonneg_left he hE
    _=2*(scalarTorusSymbol z*‖a-c‖^2+scalarTorusSymbol z*‖b-c‖^2):=by ring
    _≤_ :=mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by norm_num)

theorem actualPalmTaggedCorrectorReferencePairBound (lam mu ρ:ℝ) (hlam:0<lam) (hmu:0<mu) (p:Fin 4→ℝ) (k:Fin 2):
  complexExchangeEnergy 1 (actualDegreeOneCloudCoeff (actualPalmTaggedCorrectorSequence lam ρ hlam p k-actualPalmTaggedCorrectorSequence mu ρ hmu p k))≤
     8*((∫⁻ z,actualTaggedCorrectorWeightedError lam ρ p k z)+(∫⁻ z,actualTaggedCorrectorWeightedError mu ρ p k z)):=by
  let u:=actualPalmTaggedCorrectorSequence lam ρ hlam p k
  let v:=actualPalmTaggedCorrectorSequence mu ρ hmu p k
  apply (actualDegreeOneReferenceFourierBound (u-v)).trans
  have hAE:∀ᵐ z:UnitTorus2 ∂volume,
    jointMomentumSpectrum (u-v) z=actualDegreeOneTransportCorrector lam ρ (actualPalmTaggedVelocity p) (actualPalmTaggedFourierSource ρ p k) z-
      actualDegreeOneTransportCorrector mu ρ (actualPalmTaggedVelocity p) (actualPalmTaggedFourierSource ρ p k) z:=by
    have h:jointMomentumSpectrum (u-v)=jointMomentumSpectrum u-jointMomentumSpectrum v:=by
      unfold jointMomentumSpectrum; exact map_sub _ _ _
    rw [h]
    filter_upwards [Lp.coeFn_sub (jointMomentumSpectrum u) (jointMomentumSpectrum v),actualPalmTaggedCorrectorSequenceSpectrum lam ρ hlam p k,actualPalmTaggedCorrectorSequenceSpectrum mu ρ hmu p k] with z hz hu hv
    simpa [Pi.sub_apply] using hz.trans (congrArg₂ (·-·) hu hv)
  have hh:(∫⁻ z:UnitTorus2,ENNReal.ofReal (scalarTorusSymbol z*‖jointMomentumSpectrum (u-v) z‖^2))≤
    ∫⁻ z:UnitTorus2,2*(actualTaggedCorrectorWeightedError lam ρ p k z+actualTaggedCorrectorWeightedError mu ρ p k z):=by
    apply lintegral_mono_ae
    filter_upwards [hAE] with z hz
    rw [hz]
    exact actualTaggedCorrectorPairError lam mu ρ p k z
  apply (mul_le_mul_left' hh 4).trans_eq
  rw [lintegral_const_mul' _ _ (by norm_num),lintegral_add_left (actualTaggedCorrectorWeightedError_measurable _ _ _ _)]
  ring

#print axioms actualTaggedCorrectorWeightedError_measurable
#print axioms actualTaggedCorrectorPairError
#print axioms actualPalmTaggedCorrectorReferencePairBound
end
end ASEPTwoPin
