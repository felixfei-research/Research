import ASEPActualDegreeOneBulkRaisingDual
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
open Classical
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualTaggedCorrectorPairLogError (lam mu ρ:ℝ) (p:Fin 4→ℝ) (k:Fin 2) (z:UnitTorus2):
    ENNReal.ofReal (scalarTorusSymbol z*Real.log (2+2/physicalMomentumRadius z)*
      ‖actualDegreeOneTransportCorrector lam ρ (actualPalmTaggedVelocity p) (actualPalmTaggedFourierSource ρ p k) z-
        actualDegreeOneTransportCorrector mu ρ (actualPalmTaggedVelocity p) (actualPalmTaggedFourierSource ρ p k) z‖^2)≤
      2*(actualTaggedCorrectorWeightedError lam ρ p k z+actualTaggedCorrectorWeightedError mu ρ p k z):=by
  let a:=actualDegreeOneTransportCorrector lam ρ (actualPalmTaggedVelocity p) (actualPalmTaggedFourierSource ρ p k) z
  let b:=actualDegreeOneTransportCorrector mu ρ (actualPalmTaggedVelocity p) (actualPalmTaggedFourierSource ρ p k) z
  let c:=actualDegreeOneTransportCorrector 0 ρ (actualPalmTaggedVelocity p) (actualPalmTaggedFourierSource ρ p k) z
  let l:=Real.log (2+2/physicalMomentumRadius z)
  let E:=scalarTorusSymbol z
  have hl:0≤l:=Real.log_nonneg (by have h:0≤2/physicalMomentumRadius z:=div_nonneg (by norm_num) (by unfold physicalMomentumRadius;positivity);linarith)
  have he:0≤E:=scalarTorusSymbol_nonneg _
  have hW:l≤actualTransportLogWeight z:=by unfold actualTransportLogWeight;change l≤1+l^2;nlinarith [sq_nonneg (l-1/2)]
  have hW':0≤actualTransportLogWeight z:=hl.trans hW
  have htri:‖a-b‖^2≤2*(‖a-c‖^2+‖b-c‖^2):=by
    have h:=norm_add_le (a-c) (c-b)
    rw [show a-c+(c-b)=a-b by ring,norm_sub_rev c b] at h
    have hh:‖a-b‖^2≤(‖a-c‖+‖b-c‖)^2:=(sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h
    nlinarith [sq_nonneg (‖a-c‖-‖b-c‖)]
  change ENNReal.ofReal (E*l*‖a-b‖^2)≤2*(ENNReal.ofReal (E*actualTransportLogWeight z*‖a-c‖^2)+ENNReal.ofReal (E*actualTransportLogWeight z*‖b-c‖^2))
  rw [←ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_ofNat (n:=2),←ofReal_mul (by norm_num:0≤(2:ℝ))]
  apply ofReal_le_ofReal
  have hh:=mul_le_mul_of_nonneg_left htri (mul_nonneg he hl)
  calc
    E*l*‖a-b‖^2≤E*l*(2*(‖a-c‖^2+‖b-c‖^2)):=hh
    _=2*(E*l*‖a-c‖^2+E*l*‖b-c‖^2):=by ring
    _≤_:=mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW he) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW he) (sq_nonneg _))) (by norm_num)

theorem actualPalmTaggedBulkRaisingDualPairBound (lam mu ρ:ℝ) (hlam:0<lam) (hmu:0<mu) (p:Fin 4→ℝ) (k:Fin 2)
    (v:Site) (hv:v≠(0,0)) (hvN:neighbor (0,0) v)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (hE:complexExchangeEnergy 2 g≠⊤):
    ENNReal.ofReal (‖actualBulkPhysicalPairing 1 v
      (actualDegreeOneCloudCoeff (actualPalmTaggedCorrectorSequence lam ρ hlam p k-actualPalmTaggedCorrectorSequence mu ρ hmu p k)) g‖)≤
      (8800:ℝ≥0∞)^(1/2:ℝ)*
      (2*((∫⁻ z,actualTaggedCorrectorWeightedError lam ρ p k z)+(∫⁻ z,actualTaggedCorrectorWeightedError mu ρ p k z)))^(1/2:ℝ)*
      (complexExchangeEnergy 2 g)^(1/2:ℝ):=by
  let u:=actualPalmTaggedCorrectorSequence lam ρ hlam p k
  let w:=actualPalmTaggedCorrectorSequence mu ρ hmu p k
  apply (actualDegreeOneBulkRaisingDual v hv hvN (u-w) g hg hE).trans
  apply mul_le_mul_right'
  apply mul_le_mul_left'
  apply ENNReal.rpow_le_rpow _ (by norm_num:0≤(1/2:ℝ))
  have hAE:∀ᵐ z:UnitTorus2 ∂volume,
    jointMomentumSpectrum (u-w) z=actualDegreeOneTransportCorrector lam ρ (actualPalmTaggedVelocity p) (actualPalmTaggedFourierSource ρ p k) z-
      actualDegreeOneTransportCorrector mu ρ (actualPalmTaggedVelocity p) (actualPalmTaggedFourierSource ρ p k) z:=by
    have h:jointMomentumSpectrum (u-w)=jointMomentumSpectrum u-jointMomentumSpectrum w:=by unfold jointMomentumSpectrum;exact map_sub _ _ _
    rw [h]
    filter_upwards [Lp.coeFn_sub (jointMomentumSpectrum u) (jointMomentumSpectrum w),actualPalmTaggedCorrectorSequenceSpectrum lam ρ hlam p k,actualPalmTaggedCorrectorSequenceSpectrum mu ρ hmu p k] with z hz hu hw
    simpa [Pi.sub_apply] using hz.trans (congrArg₂ (·-·) hu hw)
  have h: (∫⁻ z:UnitTorus2,ENNReal.ofReal (scalarTorusSymbol z*Real.log (2+2/physicalMomentumRadius z)*‖jointMomentumSpectrum (u-w) z‖^2))≤
    ∫⁻ z:UnitTorus2,2*(actualTaggedCorrectorWeightedError lam ρ p k z+actualTaggedCorrectorWeightedError mu ρ p k z):=by
    apply lintegral_mono_ae
    filter_upwards [hAE] with z hz
    rw [hz]
    exact actualTaggedCorrectorPairLogError lam mu ρ p k z
  rw [lintegral_const_mul' _ _ (by norm_num),lintegral_add_left (actualTaggedCorrectorWeightedError_measurable _ _ _ _)] at h
  exact h

#print axioms actualTaggedCorrectorPairLogError
#print axioms actualPalmTaggedBulkRaisingDualPairBound
end
end ASEPTwoPin
