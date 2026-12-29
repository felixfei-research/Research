import ASEPActualPalmBallisticTestFiberExact
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualPhysicalOrbitOrdinaryTranslate (n:ℕ) (k:Fin 2→ℤ) (u:GlobalCloudL2) (A:JointDegreeRep n):
    physicalJointSeq n (actualCloudPermutationLp (jointSiteShiftEquiv k) u) (actualReferenceVecL2 _) A=
      actualJointShift k (physicalJointSeq n u (actualReferenceVecL2 u) A):=by
  apply lp.ext;funext p
  change actualCloudPermutation (jointSiteShiftEquiv k) u (jointPhysicalShift A p)=_
  have he:actualDiagonalCloudTranslate k (u:Finset Site→ℂ)=actualCloudPermutation (jointSiteShiftEquiv k) u:=by
    funext B;rw [actualDiagonalCloudTranslatePermutation,actualJointSiteShiftSymmNeg]
  rw [←he,actualJointShift_val]
  change u (jointShiftCloud (-k) (jointShiftCloud p A.val.val.val))=u (jointShiftCloud (p-k) A.val.val.val)
  rw [jointShiftCloud_add,sub_eq_add_neg]

theorem actualPhysicalOrbitMergedDrift (n:ℕ) (ρ:ℝ) (v:Fin 2→ℝ) (u:GlobalCloudL2) (A:JointDegreeRep n):
    physicalJointSeq n (actualPalmMergedOrdinaryDriftCloud ρ v u) (actualReferenceVecL2 _) A=
      ∑ j:Fin 2,((ρ*v j/2:ℝ):ℂ) •
      (actualJointShift (Pi.single j 1) (physicalJointSeq n u (actualReferenceVecL2 u) A)-
        actualJointShift (-(Pi.single j 1)) (physicalJointSeq n u (actualReferenceVecL2 u) A)):=by
  apply lp.ext;funext p
  rw [Fin.sum_univ_two,lp.coeFn_add]
  change actualPalmMergedOrdinaryDriftCloud ρ v u (jointPhysicalShift A p)=_
  rw [actualPalmMergedOrdinaryDriftCloud_val,Fin.sum_univ_two]
  simp only [lp.coeFn_smul,lp.coeFn_sub,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.add_apply,actualJointShift_val]
  unfold actualDiagonalCloudDifference
  change _=((ρ*v 0/2:ℝ):ℂ)*(u (jointShiftCloud (p-Pi.single 0 1) A.val.val.val)-u (jointShiftCloud (p- -(Pi.single 0 1)) A.val.val.val))+
    ((ρ*v 1/2:ℝ):ℂ)*(u (jointShiftCloud (p-Pi.single 1 1) A.val.val.val)-u (jointShiftCloud (p- -(Pi.single 1 1)) A.val.val.val))
  unfold jointPhysicalShift
  change ((ρ*v 0/2:ℝ):ℂ)*(u (jointShiftCloud (-(Pi.single 0 1)) (jointShiftCloud p A.val.val.val))-u (jointShiftCloud p A.val.val.val)-
    (u (jointShiftCloud (- -(Pi.single 0 1)) (jointShiftCloud p A.val.val.val))-u (jointShiftCloud p A.val.val.val)))+
    ((ρ*v 1/2:ℝ):ℂ)*(u (jointShiftCloud (-(Pi.single 1 1)) (jointShiftCloud p A.val.val.val))-u (jointShiftCloud p A.val.val.val)-
    (u (jointShiftCloud (- -(Pi.single 1 1)) (jointShiftCloud p A.val.val.val))-u (jointShiftCloud p A.val.val.val)))=_
  simp only [jointShiftCloud_add,sub_eq_add_neg]
  ring

theorem actualPhysicalOrbitMergedDriftSpectrum (n:ℕ) (ρ:ℝ) (v:Fin 2→ℝ) (u:GlobalCloudL2) (A:JointDegreeRep n):
    (jointMomentumSpectrum (physicalJointSeq n (actualPalmMergedOrdinaryDriftCloud ρ v u) (actualReferenceVecL2 _) A):UnitTorus2→ℂ)=ᵐ[volume]
      fun z=>Complex.I*(actualReferenceFiberDrift ρ v z:ℂ)*jointMomentumSpectrum (physicalJointSeq n u (actualReferenceVecL2 u) A) z:=by
  rw [actualPhysicalOrbitMergedDrift]
  let U:=physicalJointSeq n u (actualReferenceVecL2 u) A
  let X:=jointMomentumSpectrum U
  let P:=fun j:Fin 2=>jointSpectralShift (Pi.single j 1) X
  let Q:=fun j:Fin 2=>jointSpectralShift (-(Pi.single j 1)) X
  have he (j:Fin 2):jointMomentumSpectrum (actualJointShift (Pi.single j 1) U-actualJointShift (-(Pi.single j 1)) U)=P j-Q j:=by
    unfold jointMomentumSpectrum
    rw [map_sub]
    change jointMomentumSpectrum (actualJointShift (Pi.single j 1) U)-jointMomentumSpectrum (actualJointShift (-(Pi.single j 1)) U)=_
    unfold actualJointShift P Q X
    rw [jointMomentumSpectrum_inverse,jointMomentumSpectrum_inverse]
  rw [Fin.sum_univ_two]
  unfold jointMomentumSpectrum
  rw [map_add,map_smul,map_smul]
  change (fun z=>((((ρ*v 0/2:ℝ):ℂ) • jointMomentumSpectrum _+((ρ*v 1/2:ℝ):ℂ) • jointMomentumSpectrum _) :TorusL2) z)=ᵐ[volume] _
  rw [he,he]
  filter_upwards [Lp.coeFn_add (((ρ*v 0/2:ℝ):ℂ) • (P 0-Q 0)) (((ρ*v 1/2:ℝ):ℂ) • (P 1-Q 1)),
    Lp.coeFn_smul ((ρ*v 0/2:ℝ):ℂ) (P 0-Q 0),Lp.coeFn_smul ((ρ*v 1/2:ℝ):ℂ) (P 1-Q 1),
    Lp.coeFn_sub (P 0) (Q 0),Lp.coeFn_sub (P 1) (Q 1),
    jointSpectralShift_ae (Pi.single (0:Fin 2) 1) X,jointSpectralShift_ae (-(Pi.single (0:Fin 2) 1)) X,
    jointSpectralShift_ae (Pi.single (1:Fin 2) 1) X,jointSpectralShift_ae (-(Pi.single (1:Fin 2) 1)) X] with z hA h0 h1 h2 h3 h4 h5 h6 h7
  rw [hA,Pi.add_apply,h0,h1,Pi.smul_apply,Pi.smul_apply,h2,h3,Pi.sub_apply,Pi.sub_apply]
  change P 0 z=mFourier (Pi.single (0:Fin 2) 1) z*X z at h4
  change Q 0 z=mFourier (-(Pi.single (0:Fin 2) 1)) z*X z at h5
  change P 1 z=mFourier (Pi.single (1:Fin 2) 1) z*X z at h6
  change Q 1 z=mFourier (-(Pi.single (1:Fin 2) 1)) z*X z at h7
  rw [h4,h5,h6,h7,←sub_mul,←sub_mul,actualDriftAxisCharacter,actualDriftAxisCharacter]
  unfold actualReferenceFiberDrift
  rw [Fin.sum_univ_two]
  push_cast
  simp only [smul_eq_mul]
  unfold X U jointMomentumSpectrum
  ring

#print axioms actualPhysicalOrbitOrdinaryTranslate
#print axioms actualPhysicalOrbitMergedDrift
#print axioms actualPhysicalOrbitMergedDriftSpectrum
end
end ASEPTwoPin
