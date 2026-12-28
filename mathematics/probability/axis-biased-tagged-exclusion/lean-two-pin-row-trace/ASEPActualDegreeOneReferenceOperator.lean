import ASEPActualDegreeOneTaggedPhysicalFormula
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
open Classical
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

def actualDegreeOneReferenceSymbol (ρ:ℝ) (v:Fin 2→ℝ):C(UnitTorus2,ℂ):=
  ⟨fun z=>-(scalarTorusSymbol z:ℂ)+Complex.I*(actualReferenceFiberDrift ρ v z:ℂ),
    (Complex.continuous_ofReal.comp scalarTorusSymbol_continuous).neg.add
      (continuous_const.mul (Complex.continuous_ofReal.comp (actualReferenceFiberDrift_continuous ρ v)))⟩

def actualDegreeOneReferenceOperator (ρ:ℝ) (v:Fin 2→ℝ) (u:JointOrbitSeq):JointOrbitSeq:=
  orbitWeightedSeqCLM u (actualDegreeOneReferenceSymbol ρ v)

theorem actualDegreeOneReferenceOperatorSpectrum (ρ:ℝ) (v:Fin 2→ℝ) (u:JointOrbitSeq):
    (jointMomentumSpectrum (actualDegreeOneReferenceOperator ρ v u):UnitTorus2→ℂ)=ᵐ[volume]
      fun z=>actualDegreeOneReferenceSymbol ρ v z*jointMomentumSpectrum u z:=by
  let F:=actualDegreeOneReferenceSymbol ρ v
  have h:jointMomentumSpectrum (actualDegreeOneReferenceOperator ρ v u)=
      continuousMultiplier volume id continuous_id F (jointMomentumSpectrum u):=by
    unfold actualDegreeOneReferenceOperator jointMomentumSpectrum orbitWeightedSeqCLM continuousMultiplierCLM
    change mFourierBasis.repr.symm (mFourierBasis.repr _)=_
    rw [LinearIsometryEquiv.symm_apply_apply]
    rfl
  rw [h]
  exact continuousMultiplier_ae volume id continuous_id F (jointMomentumSpectrum u)

theorem actualPalmTaggedCorrectorReferenceEquation (lam ρ:ℝ) (hlam:0<lam) (p:Fin 4→ℝ) (k:Fin 2):
    let u:=actualPalmTaggedCorrectorSequence lam ρ hlam p k
    actualPalmTaggedDriftSequence ρ p k=(lam:ℂ) • u-actualDegreeOneReferenceOperator ρ (actualPalmTaggedVelocity p) u:=by
  dsimp only
  let u:=actualPalmTaggedCorrectorSequence lam ρ hlam p k
  let f:=actualPalmTaggedDriftSequence ρ p k
  let L:=actualDegreeOneReferenceOperator ρ (actualPalmTaggedVelocity p) u
  change f=(lam:ℂ) • u-L
  apply mFourierBasis.repr.symm.injective
  change jointMomentumSpectrum f=jointMomentumSpectrum ((lam:ℂ) • u-L)
  have h:jointMomentumSpectrum ((lam:ℂ) • u-L)=(lam:ℂ) • jointMomentumSpectrum u-jointMomentumSpectrum L:=by
    unfold jointMomentumSpectrum
    rw [map_sub,map_smul]
  rw [h]
  apply Lp.ext
  filter_upwards [actualPalmTaggedCorrectorSequenceEquation lam ρ hlam p k,
    actualDegreeOneReferenceOperatorSpectrum ρ (actualPalmTaggedVelocity p) u,
    Lp.coeFn_sub ((lam:ℂ) • jointMomentumSpectrum u) (jointMomentumSpectrum L),
    Lp.coeFn_smul (lam:ℂ) (jointMomentumSpectrum u)] with z hz hL hsub hsmul
  rw [hsub,Pi.sub_apply,hsmul,Pi.smul_apply,smul_eq_mul,hL,←hz]
  change (((lam+scalarTorusSymbol z:ℝ):ℂ)-Complex.I*(actualReferenceFiberDrift ρ (actualPalmTaggedVelocity p) z:ℂ))*jointMomentumSpectrum u z=
    (lam:ℂ)*jointMomentumSpectrum u z-(-(scalarTorusSymbol z:ℂ)+Complex.I*(actualReferenceFiberDrift ρ (actualPalmTaggedVelocity p) z:ℂ))*jointMomentumSpectrum u z
  push_cast
  ring

#print axioms actualDegreeOneReferenceOperatorSpectrum
#print axioms actualPalmTaggedCorrectorReferenceEquation
end
end ASEPTwoPin
