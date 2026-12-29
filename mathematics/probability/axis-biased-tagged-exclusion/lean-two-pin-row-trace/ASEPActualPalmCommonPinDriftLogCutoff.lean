import ASEPActualPalmCommonPinHighChildTrace
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualReferenceFiberMultiplierMassLe (n:ℕ) (hn:0<n) (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1)
    (u:Finset Site→ℂ) (hu:Summable fun B=>‖u B‖^2):
    let F:=actualPhysicalBoundedMultiplier n hn p hp hb u hu
    let hF:=actualPhysicalBoundedMultiplierL2 n hn p hp hb u hu
    ∀ᵐ z:UnitTorus2 ∂volume,actualFiberMass n (actualReferenceFiberOfSpectrum n hn F hF z)≤
      actualFiberMass n (actualReferenceFiberOfSpectrum n hn u hu z):=by
  intro F hF
  letI:Countable (JointDegreeRep n):=Function.Injective.countable (f:=fun A:JointDegreeRep n=>A.val.val.val) (fun a b he=>Subtype.ext (Subtype.ext (Subtype.ext he)))
  filter_upwards [ae_all_iff.mpr (actualPhysicalBoundedSpectrum_ae n hn p hp hb u hu)] with z hz
  unfold actualFiberMass actualReferenceFiberOfSpectrum
  apply ENNReal.tsum_le_tsum;intro A
  rw [actualCovariantFiber_rep n hn _ _ (by simp [mFourier_zero]),actualCovariantFiber_rep n hn _ _ (by simp [mFourier_zero]),hz A,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hb z).1]
  apply ENNReal.ofReal_le_ofReal
  exact (sq_le_sq₀ (mul_nonneg (hb z).1 (norm_nonneg _)) (norm_nonneg _)).2 (mul_le_of_le_one_left (norm_nonneg _) (hb z).2)

theorem actualReferenceFiberBallMassLe (n:ℕ) (hn:0<n) (r:ℝ)
    (u:Finset Site→ℂ) (hu:Summable fun B=>‖u B‖^2):
    let F:=actualPhysicalBallProjection n hn r u hu
    let hF:=actualPhysicalBallL2 n hn r u hu
    ∀ᵐ z:UnitTorus2 ∂volume,actualFiberMass n (actualReferenceFiberOfSpectrum n hn F hF z)≤
      if physicalMomentumRadius z≤r then actualFiberMass n (actualReferenceFiberOfSpectrum n hn u hu z) else 0:=by
  intro F hF
  letI:Countable (JointDegreeRep n):=Function.Injective.countable (f:=fun A:JointDegreeRep n=>A.val.val.val) (fun a b he=>Subtype.ext (Subtype.ext (Subtype.ext he)))
  have H (A:JointDegreeRep n):∀ᵐ z:UnitTorus2 ∂volume,
      jointMomentumSpectrum (physicalJointSeq n F hF A) z=
        (actualMomentumBall r).indicator (jointMomentumSpectrum (physicalJointSeq n u hu A)) z:=by
    have he:physicalJointSeq n F hF A=actualJointBallProjection r (physicalJointSeq n u hu A):=by
      apply lp.ext;funext p
      exact actualPhysicalBallProjection_orbit n hn r u hu A p
    rw [he]
    unfold actualJointBallProjection
    rw [jointMomentumSpectrum_inverse]
    exact ballSpectrum_ae r (jointMomentumSpectrum (physicalJointSeq n u hu A))
  filter_upwards [ae_all_iff.mpr H] with z hz
  unfold actualFiberMass actualReferenceFiberOfSpectrum
  by_cases hr:physicalMomentumRadius z≤r
  · rw [if_pos hr]
    apply ENNReal.tsum_le_tsum;intro A
    rw [actualCovariantFiber_rep n hn _ _ (by simp [mFourier_zero]),actualCovariantFiber_rep n hn _ _ (by simp [mFourier_zero]),hz A]
    by_cases hm:z∈actualMomentumBall r
    · rw [Set.indicator_of_mem hm]
    · rw [Set.indicator_of_notMem hm];simp
  · rw [if_neg hr]
    have H0 (A:JointDegreeRep n):actualCovariantFiber n hn (fun p=>mFourier (-p) z)
        (fun A=>jointMomentumSpectrum (physicalJointSeq n F hF A) z) A.val.val.val=0:=by
      rw [actualCovariantFiber_rep n hn _ _ (by simp [mFourier_zero]),hz A,Set.indicator_of_notMem (fun hm=>hr (ball_physicalRadius r z hm))]
    simp_rw [H0];simp

#print axioms actualReferenceFiberMultiplierMassLe
#print axioms actualReferenceFiberBallMassLe
end
end ASEPTwoPin
