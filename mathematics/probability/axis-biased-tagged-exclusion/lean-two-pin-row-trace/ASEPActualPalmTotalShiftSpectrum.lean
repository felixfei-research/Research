import ASEPActualPalmFiniteGradeLocalBounds
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)):=⟨by norm_num⟩
local instance (priority:=10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
set_option maxHeartbeats 3500000

theorem actualPalmTotalShiftLaplacianHomogeneous (n:ℕ) (u:GlobalCloudL2) (hu:∀B,B.card≠n→u B=0):
    ∀B,B.card≠n→actualPalmTotalShiftLaplacian u B=0:=by
  intro B hB
  rw [actualPalmTotalShiftLaplacianApply,Fin.sum_univ_two]
  simp only [lp.coeFn_add,lp.coeFn_sub,Pi.add_apply,Pi.sub_apply,actualDiagonalTranslateLpCoe,hu B hB]
  have h (k:Fin 2→ℤ):u (jointShiftCloud k B)=0:=hu _ (by rwa [jointShiftCloud_card])
  simp [h]

theorem actualPalmTotalShiftLaplacianOrbit (n:ℕ) (u:GlobalCloudL2) (A:JointDegreeRep n):
    physicalJointSeq n (actualPalmTotalShiftLaplacian u) (actualReferenceVecL2 _) A=
      ∑j:Fin 2,((physicalJointSeq n u (actualReferenceVecL2 u) A-
        actualJointShift (Pi.single j 1) (physicalJointSeq n u (actualReferenceVecL2 u) A))+
        (physicalJointSeq n u (actualReferenceVecL2 u) A-
        actualJointShift (-(Pi.single j 1)) (physicalJointSeq n u (actualReferenceVecL2 u) A))):=by
  apply lp.ext;funext p
  rw [Fin.sum_univ_two]
  change actualPalmTotalShiftLaplacian u (jointPhysicalShift A p)=_
  rw [actualPalmTotalShiftLaplacianApply,Fin.sum_univ_two]
  simp only [lp.coeFn_add,lp.coeFn_sub,Pi.add_apply,Pi.sub_apply,actualDiagonalTranslateLpCoe,actualJointShift_val]
  change (u (jointShiftCloud p A.val.val.val)-u (jointShiftCloud (-(Pi.single 0 1)) (jointShiftCloud p A.val.val.val))+(u (jointShiftCloud p A.val.val.val)-u (jointShiftCloud (- -(Pi.single 0 1)) (jointShiftCloud p A.val.val.val))))+
    (u (jointShiftCloud p A.val.val.val)-u (jointShiftCloud (-(Pi.single 1 1)) (jointShiftCloud p A.val.val.val))+(u (jointShiftCloud p A.val.val.val)-u (jointShiftCloud (- -(Pi.single 1 1)) (jointShiftCloud p A.val.val.val))))=_
  simp only [jointShiftCloud_add,sub_eq_add_neg]
  rfl

theorem actualScalarSymbolCharacter (z:UnitTorus2):
    (scalarTorusSymbol z:ℂ)=∑j:Fin 2,((1-mFourier (Pi.single j 1) z)+(1-mFourier (-(Pi.single j 1)) z)):=by
  rw [actualSymbol_principal,Fin.sum_univ_two]
  simp only [mFourier_neg,mFourier_single,(actualDegreeOneCharacterParts (z 0)).1,
    (actualDegreeOneCharacterParts (z 1)).1,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
  push_cast
  ring

theorem actualPalmTotalShiftLaplacianOrbitSpectrum (n:ℕ) (u:GlobalCloudL2) (A:JointDegreeRep n):
    (jointMomentumSpectrum (physicalJointSeq n (actualPalmTotalShiftLaplacian u) (actualReferenceVecL2 _) A):UnitTorus2→ℂ)=ᵐ[volume]
      fun z=>(scalarTorusSymbol z:ℂ)*jointMomentumSpectrum (physicalJointSeq n u (actualReferenceVecL2 u) A) z:=by
  rw [actualPalmTotalShiftLaplacianOrbit]
  let U:=physicalJointSeq n u (actualReferenceVecL2 u) A
  let X:=jointMomentumSpectrum U
  let P:=fun j:Fin 2=>jointSpectralShift (Pi.single j 1) X
  let Q:=fun j:Fin 2=>jointSpectralShift (-(Pi.single j 1)) X
  have he (j:Fin 2):jointMomentumSpectrum (U-actualJointShift (Pi.single j 1) U+(U-actualJointShift (-(Pi.single j 1)) U))=
      (X-P j)+(X-Q j):=by
    unfold jointMomentumSpectrum
    rw [map_add,map_sub,map_sub]
    change (X-jointMomentumSpectrum (actualJointShift (Pi.single j 1) U))+
      (X-jointMomentumSpectrum (actualJointShift (-(Pi.single j 1)) U))=_
    unfold actualJointShift P Q X
    rw [jointMomentumSpectrum_inverse,jointMomentumSpectrum_inverse]
  rw [Fin.sum_univ_two]
  unfold jointMomentumSpectrum
  rw [map_add]
  change (fun z=>((jointMomentumSpectrum _+jointMomentumSpectrum _):TorusL2) z)=ᵐ[volume] _
  rw [he,he]
  filter_upwards [Lp.coeFn_add (X-P 0+(X-Q 0)) (X-P 1+(X-Q 1)),Lp.coeFn_add (X-P 0) (X-Q 0),
    Lp.coeFn_add (X-P 1) (X-Q 1),Lp.coeFn_sub X (P 0),Lp.coeFn_sub X (Q 0),Lp.coeFn_sub X (P 1),Lp.coeFn_sub X (Q 1),
    jointSpectralShift_ae (Pi.single (0:Fin 2) 1) X,jointSpectralShift_ae (-(Pi.single (0:Fin 2) 1)) X,
    jointSpectralShift_ae (Pi.single (1:Fin 2) 1) X,jointSpectralShift_ae (-(Pi.single (1:Fin 2) 1)) X] with z hA h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  rw [hA,Pi.add_apply,h0,h1,Pi.add_apply,Pi.add_apply,h2,h3,h4,h5,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply]
  change P 0 z=mFourier (Pi.single (0:Fin 2) 1) z*X z at h6
  change Q 0 z=mFourier (-(Pi.single (0:Fin 2) 1)) z*X z at h7
  change P 1 z=mFourier (Pi.single (1:Fin 2) 1) z*X z at h8
  change Q 1 z=mFourier (-(Pi.single (1:Fin 2) 1)) z*X z at h9
  rw [h6,h7,h8,h9,actualScalarSymbolCharacter,Fin.sum_univ_two]
  change _=_*X z
  ring

#print axioms actualPalmTotalShiftLaplacianHomogeneous
#print axioms actualPalmTotalShiftLaplacianOrbit
#print axioms actualScalarSymbolCharacter
#print axioms actualPalmTotalShiftLaplacianOrbitSpectrum
end
end ASEPTwoPin
