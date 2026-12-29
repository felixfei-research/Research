import ASEPActualDegreeOneCompletedNorthSkewDual
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
open Classical
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualDegreeOneMonomialShift (k:Fin 2→ℤ) (u:JointOrbitSeq):
    orbitWeightedSeqCLM u (mFourier k)=actualJointShift k u:=by
  unfold orbitWeightedSeqCLM continuousMultiplierCLM actualJointShift jointSpectrumToOrbit jointMomentumSpectrum
  change mFourierBasis.repr (continuousMultiplier volume id continuous_id (mFourier k) (mFourierBasis.repr.symm u))=
    mFourierBasis.repr (jointSpectralShift k (mFourierBasis.repr.symm u))
  congr 1

theorem actualDegreeOneMonomialOne (u:JointOrbitSeq):orbitWeightedSeqCLM u 1=u:=by
  rw [←mFourier_zero,actualDegreeOneMonomialShift]
  apply Subtype.ext
  funext k
  rw [actualJointShift_val,sub_zero]

def actualDegreeOneUniformSpatialSymbol (ρ:ℝ) (p:Fin 4→ℝ):C(UnitTorus2,ℂ):=
  ∑i:Fin 4,(p i:ℂ) • ((1-(ρ:ℂ)) • (mFourier (-(actualPalmSiteIndex (actualPalmDirection (actualNearestTagKind i))))-1)+
    (mFourier (actualPalmSiteIndex (actualPalmDirection (actualNearestTagKind i)))-1))

theorem actualDegreeOneUniformSpatialSymbolExact (ρ:ℝ) (p:Fin 4→ℝ):
    actualDegreeOneUniformSpatialSymbol ρ p=actualDegreeOneUniformResidualSymbol ρ p+actualDegreeOneReferenceSymbol ρ (actualPalmTaggedVelocity p):=by
  ext z
  unfold actualDegreeOneUniformSpatialSymbol actualDegreeOneUniformResidualSymbol
  simp only [ContinuousMap.add_apply,ContinuousMap.sub_apply,ContinuousMap.coe_mk,sub_add_cancel,ContinuousMap.sum_apply,
    ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.one_apply]
  rw [Fin.sum_univ_four]
  unfold actualDegreeOneUniformAxisSymbol
  have h0:actualPalmSiteIndex (actualPalmDirection (actualNearestTagKind 0))=jointIndex 1 0:=by funext i;fin_cases i <;> rfl
  have h1:actualPalmSiteIndex (actualPalmDirection (actualNearestTagKind 1))=jointIndex (-1) 0:=by funext i;fin_cases i <;> rfl
  have h2:actualPalmSiteIndex (actualPalmDirection (actualNearestTagKind 2))=jointIndex 0 1:=by funext i;fin_cases i <;> rfl
  have h3:actualPalmSiteIndex (actualPalmDirection (actualNearestTagKind 3))=jointIndex 0 (-1):=by funext i;fin_cases i <;> rfl
  rw [h0,h1,h2,h3]
  have hmn (a b:ℤ):-(jointIndex a b)=jointIndex (-a) (-b):=by funext i;fin_cases i <;> rfl
  simp_rw [hmn,neg_zero,neg_neg]
  have hF (a b:ℤ):mFourier (jointIndex a b) z=fourier a (z 0)*fourier b (z 1):=by
    unfold mFourier
    simp [Fin.prod_univ_two,jointIndex]
  simp only [hF,fourier_zero,ContinuousMap.one_apply,one_mul,mul_one]
  ring

theorem actualDegreeOneUniformSpatialOperatorExact (ρ:ℝ) (p:Fin 4→ℝ) (u:JointOrbitSeq) (a:Site):
    orbitWeightedSeqCLM u (actualDegreeOneUniformSpatialSymbol ρ p) (actualPalmSiteIndex a)=
      ∑i:Fin 4,(p i:ℂ)*((1-(ρ:ℂ))*(u (actualPalmSiteIndex (a+actualPalmDirection (actualNearestTagKind i)))-u (actualPalmSiteIndex a))+
        (u (actualPalmSiteIndex (a-actualPalmDirection (actualNearestTagKind i)))-u (actualPalmSiteIndex a))):=by
  unfold actualDegreeOneUniformSpatialSymbol
  rw [map_sum,lp.coeFn_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_smul,map_add,map_smul,map_sub,map_sub,actualDegreeOneMonomialShift,actualDegreeOneMonomialShift,actualDegreeOneMonomialOne]
  simp only [lp.coeFn_smul,lp.coeFn_add,lp.coeFn_sub,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul,actualJointShift_val,sub_neg_eq_add]
  have hadd (a b:Site):actualPalmSiteIndex (a+b)=actualPalmSiteIndex a+actualPalmSiteIndex b:=by funext j;fin_cases j <;> rfl
  have hsub (a b:Site):actualPalmSiteIndex (a-b)=actualPalmSiteIndex a-actualPalmSiteIndex b:=by funext j;fin_cases j <;> rfl
  rw [hadd,hsub]

#print axioms actualDegreeOneUniformSpatialSymbolExact
#print axioms actualDegreeOneUniformSpatialOperatorExact
end
end ASEPTwoPin
