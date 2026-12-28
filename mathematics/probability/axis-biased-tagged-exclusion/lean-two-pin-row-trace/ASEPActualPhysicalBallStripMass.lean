import ASEPActualBallStripCommutation
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualPhysicalOrbitPartialMomentum (n:ℕ) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (A:JointDegreeRep n) (m:ℤ):
    physicalOrbitSeq n g hg (jointHorizontalAssemble n (A,m))=
      spectrumToOrbit (partialMomentumLp m (jointMomentumSpectrum (physicalJointSeq n g hg A))) :=by
  apply lp.ext;funext k
  change physicalJointSeq n g hg A (jointIndex m k)=_
  rw [actualPartialMomentumCoeff,←mFourierBasis_repr,jointMomentumSpectrum,LinearIsometryEquiv.apply_symm_apply]

theorem actualPhysicalJointStripSequence (n:ℕ) (hn:0<n) (δ:ℝ) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (A:JointDegreeRep n):
    physicalJointSeq n (actualCloudMomentumProjection n hn δ g hg) (actualProjection_l2 n hn δ g hg) A=
      jointSpectrumToOrbit (actualJointVerticalSpectrum δ (jointMomentumSpectrum (physicalJointSeq n g hg A))):=by
  apply lp.ext;funext p
  change actualCloudMomentumProjection n hn δ g hg (jointPhysicalShift A p)=_
  have he:jointPhysicalShift A p=verticalShiftCloud (p 1) (jointHorizontalAssemble n (A,p 0)).val.val:=rfl
  rw [he,actualCloudProjection_orbit,actualPhysicalOrbitPartialMomentum]
  unfold actualOrbitMomentumProjection
  rw [momentumSpectrum_inverse,←actualPartialMomentumSpectrumStrip,actualPartialMomentumCoeff]
  unfold jointSpectrumToOrbit
  rw [mFourierBasis_repr]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem actualPhysicalBallAfterStrip (n:ℕ) (hn:0<n) (δ:ℝ) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    actualPhysicalBallProjection n hn δ (actualCloudMomentumProjection n hn δ g hg) (actualProjection_l2 n hn δ g hg)=
      actualPhysicalBallProjection n hn δ g hg:=by
  funext B
  by_cases hc:B.card=n
  · let C:DegreeCloud n:=⟨⟨B,Finset.card_pos.mp (by rw [hc];exact hn)⟩,hc⟩
    let q:=actualJointOrbitEquiv n C
    have he:jointPhysicalShift q.1 (jointIndex q.2.1 q.2.2)=B:=congrArg (fun C:DegreeCloud n=>C.val.val) ((actualJointOrbitEquiv n).symm_apply_apply C)
    rw [←he,actualPhysicalBallProjection_orbit,actualPhysicalBallProjection_orbit,actualPhysicalJointStripSequence]
    unfold actualJointBallProjection
    rw [jointMomentumSpectrum_inverse,actualJointBallVerticalSpectrumIdentity]
  · rw [actualPhysicalBallProjection_homogeneous _ _ _ _ _ _ hc,actualPhysicalBallProjection_homogeneous _ _ _ _ _ _ hc]

theorem actualPhysicalBallMassLeStrip (n:ℕ) (hn:0<n) (δ:ℝ) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    homogeneousSqMass n (actualPhysicalBallProjection n hn δ g hg)≤
      homogeneousSqMass n (actualCloudMomentumProjection n hn δ g hg):=by
  rw [←actualPhysicalBallAfterStrip n hn δ g hg]
  exact actualPhysicalBallMassContraction n hn δ _ _

#print axioms actualPhysicalJointStripSequence
#print axioms actualPhysicalBallAfterStrip
#print axioms actualPhysicalBallMassLeStrip
end
end ASEPTwoPin
