import ASEPActualDegreeOnePermutationGradientDual
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualDegreeOneCompletedPinPair (u w:JointOrbitSeq) (j:TaggedShiftKind):ℂ:=
  let a:=squeezeSite (actualPalmDirection j)
  let b:=squeezeSite (-actualPalmDirection j)
  star (w (actualPalmSiteIndex b))*(u (actualPalmSiteIndex a)-u (actualPalmSiteIndex b))+
    star (w (actualPalmSiteIndex a))*(u (actualPalmSiteIndex b)-u (actualPalmSiteIndex a))

theorem actualDegreeOneCompletedPinPairExact (u w:JointOrbitSeq) (j:TaggedShiftKind):
    (∑'x:Site,star (w (actualPalmSiteIndex x))*(actualDegreeOneCompletedPin u j x+
      actualDegreeOneCompletedPin u (actualPalmReverseTagKind j) x))=actualDegreeOneCompletedPinPair u w j:=by
  let a:=squeezeSite (actualPalmDirection j)
  let b:=squeezeSite (-actualPalmDirection j)
  let P:=fun x:Site=>star (w (actualPalmSiteIndex x))*actualDegreeOneCompletedPin u j x
  let Q:=fun x:Site=>star (w (actualPalmSiteIndex x))*actualDegreeOneCompletedPin u (actualPalmReverseTagKind j) x
  have hP:Summable P:=summable_of_ne_finset_zero (s:={b}) (fun x hx=>by
    unfold P actualDegreeOneCompletedPin
    rw [if_neg (by simpa [b] using hx),mul_zero])
  have hQ:Summable Q:=summable_of_ne_finset_zero (s:={a}) (fun x hx=>by
    unfold Q actualDegreeOneCompletedPin
    rw [actualPalmReverseTagDirection,neg_neg,if_neg (by simpa [a] using hx),mul_zero])
  simp_rw [mul_add]
  change (∑'x,(P x+Q x))=_
  rw [hP.tsum_add hQ,tsum_eq_single b (fun x hx=>by unfold P actualDegreeOneCompletedPin;rw [if_neg hx,mul_zero]),
    tsum_eq_single a (fun x hx=>by unfold Q actualDegreeOneCompletedPin;rw [actualPalmReverseTagDirection,neg_neg,if_neg hx,mul_zero])]
  unfold P Q actualDegreeOneCompletedPin
  rw [actualPalmReverseTagDirection,neg_neg,if_pos rfl,if_pos rfl]
  unfold actualDegreeOneCompletedMove actualDegreeOneCompletedPinPair
  rw [actualPalmSiteReverseLanding,actualPalmReverseTagEquiv,show (actualPalmSiteEquiv j).symm a=b from (Equiv.symm_apply_eq _).2 (actualPalmSiteReverseLanding j).symm]

theorem actualDegreeOneCompletedPinPairDual (u w:JointOrbitSeq) (j:TaggedShiftKind):
    ENNReal.ofReal (‖actualDegreeOneCompletedPinPair u w j‖^2)≤
      16*complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u)*complexExchangeEnergy 1 (actualDegreeOneCloudCoeff w):=by
  let a:=squeezeSite (actualPalmDirection j)
  let b:=squeezeSite (-actualPalmDirection j)
  unfold actualDegreeOneCompletedPinPair
  change ENNReal.ofReal (‖star (w (actualPalmSiteIndex b))*(u (actualPalmSiteIndex a)-u (actualPalmSiteIndex b))+
    star (w (actualPalmSiteIndex a))*(u (actualPalmSiteIndex b)-u (actualPalmSiteIndex a))‖^2)≤_
  rw [show star (w (actualPalmSiteIndex b))*(u (actualPalmSiteIndex a)-u (actualPalmSiteIndex b))+
    star (w (actualPalmSiteIndex a))*(u (actualPalmSiteIndex b)-u (actualPalmSiteIndex a))=
    star (w (actualPalmSiteIndex b)-w (actualPalmSiteIndex a))*(u (actualPalmSiteIndex a)-u (actualPalmSiteIndex b)) by rw [star_sub];ring,
    norm_mul,norm_star,mul_pow,ENNReal.ofReal_mul (sq_nonneg _)]
  have hcost (f:JointOrbitSeq):ENNReal.ofReal (‖f (actualPalmSiteIndex a)-f (actualPalmSiteIndex b)‖^2)≤4*complexExchangeEnergy 1 (actualDegreeOneCloudCoeff f):=by
    have h:=actualDegreeOneCompletedMoveEnergy f j
    unfold actualScalarMoveEnergy at h
    apply le_trans _ h
    have hh:=ENNReal.le_tsum (f:=fun x:Site=>ENNReal.ofReal (‖f (actualPalmSiteIndex (actualPalmSiteEquiv j x))-f (actualPalmSiteIndex x)‖^2)) b
    rw [show actualPalmSiteEquiv j b=a from actualPalmSiteReverseLanding j] at hh
    exact hh
  rw [norm_sub_rev (w (actualPalmSiteIndex b)) (w (actualPalmSiteIndex a))]
  exact (mul_le_mul' (hcost w) (hcost u)).trans_eq (by ring)

#print axioms actualDegreeOneCompletedPinPairExact
#print axioms actualDegreeOneCompletedPinPairDual
end
end ASEPTwoPin
