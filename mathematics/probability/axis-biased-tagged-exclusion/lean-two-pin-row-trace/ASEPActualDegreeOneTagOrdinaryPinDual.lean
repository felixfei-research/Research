import ASEPActualDegreeOnePinDerivativeDual
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
open Classical
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

def actualDegreeOneDirectionMultiplier (j:TaggedShiftKind):C(UnitTorus2,ℂ):=
  mFourier (actualPalmSiteIndex (actualPalmDirection j))-1

theorem actualDegreeOneDirectionNeighbor (j:TaggedShiftKind):neighbor (0,0) (actualPalmDirection j):=by
  cases j <;> norm_num [neighbor,actualPalmDirection]

theorem actualDegreeOneDirectionMultiplierBound (j:TaggedShiftKind) (z:UnitTorus2):
    ‖actualDegreeOneDirectionMultiplier j z‖^2≤(1:ℝ)*scalarTorusSymbol z:=by
  change ‖mFourier (actualPalmSiteIndex (actualPalmDirection j)) z-1‖^2≤_
  rw [←actualDegreeOneCharacterNegNorm,norm_sub_rev]
  simpa using actualDegreeOneNeighborSymbolBound (actualPalmDirection j) (actualDegreeOneDirectionNeighbor j) z

theorem actualDegreeOneDirectionMultiplierShift (j:TaggedShiftKind) (u:JointOrbitSeq):
    orbitWeightedSeqCLM u (actualDegreeOneDirectionMultiplier j)=actualJointShift (actualPalmSiteIndex (actualPalmDirection j)) u-u:=by
  apply mFourierBasis.repr.symm.injective
  let k:=actualPalmSiteIndex (actualPalmDirection j)
  let W:=actualDegreeOneDirectionMultiplier j
  have h:jointMomentumSpectrum (orbitWeightedSeqCLM u W)=continuousMultiplier volume id continuous_id W (jointMomentumSpectrum u):=by
    unfold jointMomentumSpectrum orbitWeightedSeqCLM continuousMultiplierCLM
    change mFourierBasis.repr.symm (mFourierBasis.repr _)=_
    rw [LinearIsometryEquiv.symm_apply_apply];rfl
  change jointMomentumSpectrum (orbitWeightedSeqCLM u W)=jointMomentumSpectrum (actualJointShift k u-u)
  rw [h]
  have he:jointMomentumSpectrum (actualJointShift k u-u)=jointSpectralShift k (jointMomentumSpectrum u)-jointMomentumSpectrum u:=by
    unfold jointMomentumSpectrum
    rw [map_sub]
    change jointMomentumSpectrum (actualJointShift k u)-jointMomentumSpectrum u=_
    unfold actualJointShift
    rw [jointMomentumSpectrum_inverse]
    rfl
  rw [he]
  apply Lp.ext
  filter_upwards [continuousMultiplier_ae volume id continuous_id W (jointMomentumSpectrum u),Lp.coeFn_sub (jointSpectralShift k (jointMomentumSpectrum u)) (jointMomentumSpectrum u),jointSpectralShift_ae k (jointMomentumSpectrum u)] with z hz hsub hs
  rw [hz,id_eq,hsub,Pi.sub_apply,hs]
  change (mFourier k z-1)*jointMomentumSpectrum u z=_
  ring

theorem actualDegreeOneOrdinaryPinDual (j:TaggedShiftKind) (u:JointOrbitSeq) (a:Site)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (hE:complexExchangeEnergy 2 g≠⊤):
    ENNReal.ofReal (‖inner ℂ (actualOneTupleLine (pinSlice a g) (pinSlice_l2 g a hg))
      (actualJointShift (actualPalmSiteIndex (actualPalmDirection j)) u-u)‖)≤
      ((9:ℝ≥0∞)*(∫⁻ z:UnitTorus2,ENNReal.ofReal (scalarTorusSymbol z*actualTransportLogWeight z*‖jointMomentumSpectrum u z‖^2)))^(1/2:ℝ)*
      ((2304000:ℝ≥0∞)*complexExchangeEnergy 2 g)^(1/2:ℝ):=by
  rw [←actualDegreeOneDirectionMultiplierShift]
  simpa using actualDegreeOnePinDerivativeDual (actualDegreeOneDirectionMultiplier j) 1 (by norm_num) (actualDegreeOneDirectionMultiplierBound j) u a g hg hE

#print axioms actualDegreeOneDirectionMultiplierShift
#print axioms actualDegreeOneOrdinaryPinDual
end
end ASEPTwoPin
