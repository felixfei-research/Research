import ASEPActualPalmBallisticTestEnergy
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
set_option maxHeartbeats 1500000

theorem actualReferenceFiberMassInnerTermIntegralFinite (n:ℕ) (hn:0<n) (u v:GlobalCloudL2):
    (∑' A:JointDegreeRep n,∫⁻z:UnitTorus2,‖star (jointMomentumSpectrum (physicalJointSeq n u (actualReferenceVecL2 u) A) z)*
      jointMomentumSpectrum (physicalJointSeq n v (actualReferenceVecL2 v) A) z‖ₑ)≠⊤:=by
  letI:Countable (JointDegreeRep n):=Function.Injective.countable (f:=fun A:JointDegreeRep n=>A.val.val.val) (fun a b he=>Subtype.ext (Subtype.ext (Subtype.ext he)))
  let U:=fun A:JointDegreeRep n=>jointMomentumSpectrum (physicalJointSeq n u (actualReferenceVecL2 u) A)
  let V:=fun A:JointDegreeRep n=>jointMomentumSpectrum (physicalJointSeq n v (actualReferenceVecL2 v) A)
  let Q:=fun A:JointDegreeRep n=>fun z:UnitTorus2=>star (U A z)*V A z
  have hm (A:JointDegreeRep n):AEStronglyMeasurable (Q A) volume:=
    ((Lp.memLp (U A)).aestronglyMeasurable.star).mul (Lp.memLp (V A)).aestronglyMeasurable
  change (∑' A,∫⁻z,‖Q A z‖ₑ)≠⊤
  rw [←lintegral_tsum (fun A=>(hm A).aemeasurable.enorm)]
  have hU:(∫⁻z:UnitTorus2,∑' A,ENNReal.ofReal (‖U A z‖^2))≠⊤:=by
    have he:(fun z:UnitTorus2=>∑' A,ENNReal.ofReal (‖U A z‖^2))=fun z=>actualFiberMass n (actualReferenceFiberOfSpectrum n hn u (actualReferenceVecL2 u) z):=by
      funext z;unfold actualFiberMass actualReferenceFiberOfSpectrum U
      apply tsum_congr;intro A
      rw [actualCovariantFiber_rep n hn _ _ (by simp [mFourier_zero])]
    rw [he,actualReferenceMassDirectIntegral]
    apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) (actualReferenceVecL2 u)]
    unfold homogeneousSqMass;apply ENNReal.tsum_le_tsum;intro B;split_ifs <;> simp
  have hV:(∫⁻z:UnitTorus2,∑' A,ENNReal.ofReal (‖V A z‖^2))≠⊤:=by
    have he:(fun z:UnitTorus2=>∑' A,ENNReal.ofReal (‖V A z‖^2))=fun z=>actualFiberMass n (actualReferenceFiberOfSpectrum n hn v (actualReferenceVecL2 v) z):=by
      funext z;unfold actualFiberMass actualReferenceFiberOfSpectrum V
      apply tsum_congr;intro A
      rw [actualCovariantFiber_rep n hn _ _ (by simp [mFourier_zero])]
    rw [he,actualReferenceMassDirectIntegral]
    apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) (actualReferenceVecL2 v)]
    unfold homogeneousSqMass;apply ENNReal.tsum_le_tsum;intro B;split_ifs <;> simp
  have hle:∀z:UnitTorus2,(∑' A,‖Q A z‖ₑ)≤(∑' A,ENNReal.ofReal (‖U A z‖^2))+(∑' A,ENNReal.ofReal (‖V A z‖^2)):=by
    intro z
    rw [←ENNReal.tsum_add]
    apply ENNReal.tsum_le_tsum;intro A
    unfold Q
    rw [←ofReal_norm,norm_mul,norm_star,←ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (‖U A z‖-‖V A z‖)])
  apply ne_top_of_le_ne_top _ (lintegral_mono hle)
  have hMeas:AEMeasurable (fun z:UnitTorus2=>∑' A,ENNReal.ofReal (‖U A z‖^2)) volume:=by
    apply (actualReferenceFiberMass_measurable n hn u (actualReferenceVecL2 u)).congr
    filter_upwards with z
    unfold actualFiberMass actualReferenceFiberOfSpectrum U
    apply tsum_congr;intro A
    rw [actualCovariantFiber_rep n hn _ _ (by simp [mFourier_zero])]
  rw [lintegral_add_left' hMeas]
  exact ENNReal.add_ne_top.mpr ⟨hU,hV⟩

theorem actualReferenceFiberMassInnerIntegral (n:ℕ) (hn:0<n) (u v:GlobalCloudL2)
    (hU:∀B,B.card≠n→u B=0):
    inner ℂ u v=∫ z:UnitTorus2,actualReferenceFiberMassInner n
      (actualReferenceFiberOfSpectrum n hn u (actualReferenceVecL2 u) z)
      (actualReferenceFiberOfSpectrum n hn v (actualReferenceVecL2 v) z):=by
  letI:Countable (JointDegreeRep n):=Function.Injective.countable (f:=fun A:JointDegreeRep n=>A.val.val.val) (fun a b he=>Subtype.ext (Subtype.ext (Subtype.ext he)))
  let W:=fun B:Finset Site=>star (u B)*v B
  have hs:Function.support W⊆{B:Finset Site|B.card=n}:=by
    intro B hB;by_contra he
    exact hB (by unfold W;rw [hU B he,star_zero,zero_mul])
  have hsum:Summable W:=actualGlobalCloudPairSummable u v
  rw [actualGlobalCloudInnerExact]
  unfold actualCylinderCoefficientInner
  change (∑'B,W B)=_
  rw [←tsum_subtype_eq_of_support_subset hs]
  let e:=jointCloudIndexEquiv n hn
  have hj:(∑' B:{B:Finset Site//B.card=n},W B.val)=∑' A:JointDegreeRep n,∑' p:Fin 2→ℤ,W (jointPhysicalShift A p):=by
    rw [←e.symm.tsum_eq (fun B:{B:Finset Site//B.card=n}=>W B.val)]
    have hh:Summable (fun q:JointDegreeRep n×(Fin 2→ℤ)=>W (jointPhysicalShift q.1 q.2)):=e.symm.summable_iff.mpr (hsum.subtype _)
    exact hh.tsum_prod
  change (∑'B:{B:Finset Site//B.card=n},W B.val)=_
  rw [hj]
  let U:=fun A:JointDegreeRep n=>jointMomentumSpectrum (physicalJointSeq n u (actualReferenceVecL2 u) A)
  let V:=fun A:JointDegreeRep n=>jointMomentumSpectrum (physicalJointSeq n v (actualReferenceVecL2 v) A)
  let Q:=fun A:JointDegreeRep n=>fun z:UnitTorus2=>star (U A z)*V A z
  have hm (A:JointDegreeRep n):AEStronglyMeasurable (Q A) volume:=
    ((Lp.memLp (U A)).aestronglyMeasurable.star).mul (Lp.memLp (V A)).aestronglyMeasurable
  have hf:(∑'A,∫⁻z,‖Q A z‖ₑ)≠⊤:=actualReferenceFiberMassInnerTermIntegralFinite n hn u v
  have he:(fun z:UnitTorus2=>actualReferenceFiberMassInner n
      (actualReferenceFiberOfSpectrum n hn u (actualReferenceVecL2 u) z)
      (actualReferenceFiberOfSpectrum n hn v (actualReferenceVecL2 v) z))=fun z=>∑' A,Q A z:=by
    funext z;unfold actualReferenceFiberMassInner actualReferenceFiberOfSpectrum Q U V
    apply tsum_congr;intro A
    rw [actualCovariantFiber_rep n hn _ _ (by simp [mFourier_zero]),actualCovariantFiber_rep n hn _ _ (by simp [mFourier_zero])]
  rw [he,integral_tsum hm hf]
  apply tsum_congr;intro A
  let a:=physicalJointSeq n u (actualReferenceVecL2 u) A
  let b:=physicalJointSeq n v (actualReferenceVecL2 v) A
  have h:=LinearIsometryEquiv.inner_map_map mFourierBasis.repr.symm a b
  change inner ℂ (U A) (V A)=inner ℂ a b at h
  rw [L2.inner_def,lp.inner_eq_tsum] at h
  simp only [RCLike.inner_apply] at h
  convert h.symm using 1
  · apply tsum_congr;intro p;exact mul_comm _ _
  · apply integral_congr_ae;filter_upwards with z;exact mul_comm _ _

#print axioms actualReferenceFiberMassInnerTermIntegralFinite
#print axioms actualReferenceFiberMassInnerIntegral
end
end ASEPTwoPin
