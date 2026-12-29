import ASEPActualDegreeOneCompletedPinDual
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualDegreeOneCompletedMoveDefectPair (u w:JointOrbitSeq) (j:TaggedShiftKind):ℂ:=
  actualScalarMovePair (fun x=>u (actualPalmSiteIndex x)) (fun x=>w (actualPalmSiteIndex x)) (actualPalmSiteEquiv j)-
    actualScalarMovePair (fun x=>u (actualPalmSiteIndex x)) (fun x=>w (actualPalmSiteIndex x)) (Equiv.addRight (actualPalmDirection j))

theorem actualDegreeOneFlatReverseEquiv (j:TaggedShiftKind):
    (Equiv.addRight (actualPalmDirection j)).symm=Equiv.addRight (actualPalmDirection (actualPalmReverseTagKind j)):=by
  rw [actualPalmReverseTagDirection]
  apply Equiv.ext
  intro a
  change a-actualPalmDirection j=a+ -actualPalmDirection j
  rw [sub_eq_add_neg]

theorem actualDegreeOneCompletedMoveDefectSymmetric (u w:JointOrbitSeq) (j:TaggedShiftKind) (R:Finset Site)
    (hR:∀a∉R,w (actualPalmSiteIndex a)=0)
    (hU:complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u)≠⊤)
    (hW:complexExchangeEnergy 1 (actualDegreeOneCloudCoeff w)≠⊤):
    ‖actualDegreeOneCompletedMoveDefectPair u w j+actualDegreeOneCompletedMoveDefectPair u w (actualPalmReverseTagKind j)‖^2≤
      34*(complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u)).toReal*(complexExchangeEnergy 1 (actualDegreeOneCloudCoeff w)).toReal:=by
  let f:=fun x=>u (actualPalmSiteIndex x)
  let g:=fun x=>w (actualPalmSiteIndex x)
  let e:=actualPalmSiteEquiv j
  let t:=Equiv.addRight (actualPalmDirection j)
  let U:=complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u)
  let W:=complexExchangeEnergy 1 (actualDegreeOneCloudCoeff w)
  unfold actualDegreeOneCompletedMoveDefectPair
  rw [actualPalmReverseTagEquiv j,←actualDegreeOneFlatReverseEquiv j]
  change ‖actualScalarMovePair f g e-actualScalarMovePair f g t+
    (actualScalarMovePair f g e.symm-actualScalarMovePair f g t.symm)‖^2≤34*U.toReal*W.toReal
  rw [show actualScalarMovePair f g e-actualScalarMovePair f g t+(actualScalarMovePair f g e.symm-actualScalarMovePair f g t.symm)=
    (actualScalarMovePair f g e+actualScalarMovePair f g e.symm)-(actualScalarMovePair f g t+actualScalarMovePair f g t.symm) by ring,
    actualScalarMovePairSymmetric f g e R hR,actualScalarMovePairSymmetric f g t R hR,
    show -actualScalarMoveGradientPair f g e- -actualScalarMoveGradientPair f g t=actualScalarMoveGradientPair f g t-actualScalarMoveGradientPair f g e by ring]
  have hE:ENNReal.ofReal (‖actualScalarMoveGradientPair f g e‖^2)≤16*U*W:=
    (actualScalarMoveGradientDual f g e R hR).trans ((mul_le_mul' (actualDegreeOneCompletedMoveEnergy u j) (actualDegreeOneCompletedMoveEnergy w j)).trans_eq (by ring))
  have hv:neighbor 0 (actualPalmDirection j):=by cases j <;> norm_num [neighbor,actualPalmDirection]
  have hT:ENNReal.ofReal (‖actualScalarMoveGradientPair f g t‖^2)≤U*W:=
    (actualScalarMoveGradientDual f g t R hR).trans (mul_le_mul' (actualDegreeOneFlatMoveEnergy u _ hv) (actualDegreeOneFlatMoveEnergy w _ hv))
  have hE':‖actualScalarMoveGradientPair f g e‖^2≤16*U.toReal*W.toReal:=by
    have h:=ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hU) hW) hE
    simpa [ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _)] using h
  have hT':‖actualScalarMoveGradientPair f g t‖^2≤U.toReal*W.toReal:=by
    have h:=ENNReal.toReal_mono (ENNReal.mul_ne_top hU hW) hT
    simpa [ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _)] using h
  have h:=actualStripPathSquare (actualScalarMoveGradientPair f g t) 0 (actualScalarMoveGradientPair f g e)
  simp [norm_neg] at h
  nlinarith

theorem actualDegreeOneCompletedMoveDefectSkew (u w:JointOrbitSeq) (j:TaggedShiftKind) (R:Finset Site)
    (hR:∀a∉R,u (actualPalmSiteIndex a)=0∧w (actualPalmSiteIndex a)=0)
    (hU:complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u)≠⊤)
    (hW:complexExchangeEnergy 1 (actualDegreeOneCloudCoeff w)≠⊤):
    ‖actualDegreeOneCompletedMoveDefectPair u w j-actualDegreeOneCompletedMoveDefectPair u w (actualPalmReverseTagKind j)‖^2≤
      1032*(complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u)).toReal*(complexExchangeEnergy 1 (actualDegreeOneCloudCoeff w)).toReal:=by
  let f:=fun x=>u (actualPalmSiteIndex x)
  let g:=fun x=>w (actualPalmSiteIndex x)
  have hR' (a:Site) (ha:a∉R):g a=0:=(hR a ha).2
  have hn:‖actualDegreeOneCompletedMoveDefectPair u w .verticalForward-actualDegreeOneCompletedMoveDefectPair u w .verticalReverse‖^2≤
    1032*(complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u)).toReal*(complexExchangeEnergy 1 (actualDegreeOneCloudCoeff w)).toReal:=by
    unfold actualDegreeOneCompletedMoveDefectPair
    change ‖actualScalarMovePair f g (actualPalmSiteEquiv .verticalForward)-actualScalarMovePair f g (Equiv.addRight (0,1))-
      (actualScalarMovePair f g (actualPalmSiteEquiv (actualPalmReverseTagKind .verticalForward))-
      actualScalarMovePair f g (Equiv.addRight (actualPalmDirection (actualPalmReverseTagKind .verticalForward))))‖^2≤_
    rw [actualPalmReverseTagEquiv,←actualDegreeOneFlatReverseEquiv]
    rw [show actualPalmDirection .verticalForward=(0,1) from rfl]
    rw [show actualScalarMovePair f g (actualPalmSiteEquiv .verticalForward)-actualScalarMovePair f g (Equiv.addRight (0,1))-
      (actualScalarMovePair f g (actualPalmSiteEquiv .verticalForward).symm-actualScalarMovePair f g (Equiv.addRight (0,1)).symm)=
      (actualScalarMovePair f g (actualPalmSiteEquiv .verticalForward)-actualScalarMovePair f g (actualPalmSiteEquiv .verticalForward).symm)-
        (actualScalarMovePair f g (Equiv.addRight (0,1))-actualScalarMovePair f g (Equiv.addRight (0,1)).symm) by ring,
      actualScalarMovePairSkew f g _ R hR',actualScalarMovePairSkew f g _ R hR']
    exact actualDegreeOneCompletedNorthSkewDefect u w R hR hU hW
  have he:actualDegreeOneCompletedMoveDefectPair u w .horizontalForward=0:=by
    unfold actualDegreeOneCompletedMoveDefectPair
    have h:actualPalmSiteEquiv .horizontalForward=Equiv.addRight (1,0):=by apply Equiv.ext;intro a;rcases a with ⟨x,y⟩;simp [actualPalmSiteEquiv,horizontalShiftEquiv,horizontalShiftSite,Prod.mk_add_mk,add_comm]
    rw [h];simp [actualPalmDirection]
  have hw:actualDegreeOneCompletedMoveDefectPair u w .horizontalReverse=0:=by
    unfold actualDegreeOneCompletedMoveDefectPair
    have h:actualPalmSiteEquiv .horizontalReverse=Equiv.addRight (-1,0):=by apply Equiv.ext;intro a;rcases a with ⟨x,y⟩;simp [actualPalmSiteEquiv,horizontalShiftEquiv,horizontalShiftSite,Prod.mk_add_mk,add_comm]
    rw [h];simp [actualPalmDirection]
  cases j
  · rw [show actualPalmReverseTagKind .horizontalForward=.horizontalReverse from rfl,he,hw];simp;positivity
  · rw [show actualPalmReverseTagKind .horizontalReverse=.horizontalForward from rfl,hw,he];simp;positivity
  · exact hn
  · rw [show actualPalmReverseTagKind .verticalReverse=.verticalForward from rfl,norm_sub_rev];exact hn

#print axioms actualDegreeOneCompletedMoveDefectSymmetric
#print axioms actualDegreeOneCompletedMoveDefectSkew
end
end ASEPTwoPin
