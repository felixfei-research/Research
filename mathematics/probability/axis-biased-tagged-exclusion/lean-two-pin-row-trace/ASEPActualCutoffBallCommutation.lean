import ASEPActualCutoffHighScalarIdentity
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualBallSpectrumBoundedCommutation (r:ℝ) (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1) (u:TorusL2):
    ballSpectrum r (actualBoundedTorusMultiplier p hp hb u)=actualBoundedTorusMultiplier p hp hb (ballSpectrum r u):=by
  apply Lp.ext
  filter_upwards [ballSpectrum_ae r (actualBoundedTorusMultiplier p hp hb u),
    actualBoundedTorusMultiplier_ae p hp hb u,actualBoundedTorusMultiplier_ae p hp hb (ballSpectrum r u),ballSpectrum_ae r u] with z h1 h2 h3 h4
  rw [h1,h3]
  by_cases hz:z∈actualMomentumBall r
  · rw [Set.indicator_of_mem hz,h2,h4,Set.indicator_of_mem hz]
  · rw [Set.indicator_of_notMem hz,h4,Set.indicator_of_notMem hz,mul_zero]

theorem actualBallSpectrumIdempotent (r:ℝ) (u:TorusL2):
    ballSpectrum r (ballSpectrum r u)=ballSpectrum r u:=by
  apply Lp.ext
  filter_upwards [ballSpectrum_ae r (ballSpectrum r u),ballSpectrum_ae r u] with z h1 h2
  rw [h1]
  by_cases hz:z∈actualMomentumBall r
  · rw [Set.indicator_of_mem hz]
  · rw [Set.indicator_of_notMem hz,h2,Set.indicator_of_notMem hz]

theorem actualJointBallBoundedCommutation (r:ℝ) (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1) (u:JointOrbitSeq):
    actualJointBallProjection r (actualBoundedJointMultiplier p hp hb u)=actualBoundedJointMultiplier p hp hb (actualJointBallProjection r u):=by
  unfold actualJointBallProjection actualBoundedJointMultiplier
  rw [jointMomentumSpectrum_inverse,jointMomentumSpectrum_inverse,actualBallSpectrumBoundedCommutation]

theorem actualJointBallIdempotent (r:ℝ) (u:JointOrbitSeq):
    actualJointBallProjection r (actualJointBallProjection r u)=actualJointBallProjection r u:=by
  unfold actualJointBallProjection
  rw [jointMomentumSpectrum_inverse,actualBallSpectrumIdempotent]

theorem actualPhysicalBoundedMultiplierL2 (n:ℕ) (hn:0<n) (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    Summable fun B=>‖actualPhysicalBoundedMultiplier n hn p hp hb g hg B‖^2:=by
  have hm:homogeneousSqMass n g≠⊤:=by
    apply ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r:=∑' B,‖g B‖^2))
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hg]
    unfold homogeneousSqMass
    apply ENNReal.tsum_le_tsum;intro B;split_ifs <;> simp
  have ht:=ne_top_of_le_ne_top hm (actualPhysicalBoundedMultiplierMass n hn p hp hb g hg)
  have he:(∑'B,ENNReal.ofReal (‖actualPhysicalBoundedMultiplier n hn p hp hb g hg B‖^2))=
      homogeneousSqMass n (actualPhysicalBoundedMultiplier n hn p hp hb g hg):=by
    unfold homogeneousSqMass
    apply tsum_congr;intro B;split_ifs with h
    · rfl
    · rw [actualPhysicalBoundedMultiplier_homogeneous _ _ _ _ _ _ _ _ h]
      simp
  rw [←he] at ht
  simpa [ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.summable_toReal ht

theorem actualPhysicalBoundedMultiplierJointSeq (n:ℕ) (hn:0<n) (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (A:JointDegreeRep n):
    physicalJointSeq n (actualPhysicalBoundedMultiplier n hn p hp hb g hg) (actualPhysicalBoundedMultiplierL2 n hn p hp hb g hg) A=
      actualBoundedJointMultiplier p hp hb (physicalJointSeq n g hg A):=by
  apply lp.ext;funext q
  exact actualPhysicalBoundedMultiplier_orbit n hn p hp hb g hg A q

theorem actualPhysicalBallJointSeq (n:ℕ) (hn:0<n) (r:ℝ)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (A:JointDegreeRep n):
    physicalJointSeq n (actualPhysicalBallProjection n hn r g hg) (actualPhysicalBallL2 n hn r g hg) A=
      actualJointBallProjection r (physicalJointSeq n g hg A):=by
  apply lp.ext;funext q
  exact actualPhysicalBallProjection_orbit n hn r g hg A q

theorem actualPhysicalBallBoundedCommutation (n:ℕ) (hn:0<n) (r:ℝ) (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    actualPhysicalBallProjection n hn r (actualPhysicalBoundedMultiplier n hn p hp hb g hg) (actualPhysicalBoundedMultiplierL2 n hn p hp hb g hg)=
    actualPhysicalBoundedMultiplier n hn p hp hb (actualPhysicalBallProjection n hn r g hg) (actualPhysicalBallL2 n hn r g hg):=by
  funext B
  by_cases h:B.card=n
  · let A0:DegreeCloud n:=⟨⟨B,Finset.card_pos.mp (by rwa [h])⟩,h⟩
    let q:=actualJointOrbitEquiv n A0
    have he:jointPhysicalShift q.1 (jointIndexEquiv.symm (q.2))=B:=by
      change ((actualJointOrbitEquiv n).symm (q.1,q.2)).val.val=B
      change ((actualJointOrbitEquiv n).symm q).val.val=B
      rw [Equiv.symm_apply_apply]
    rw [←he,actualPhysicalBallProjection_orbit,actualPhysicalBoundedMultiplier_orbit,
      actualPhysicalBoundedMultiplierJointSeq,actualPhysicalBallJointSeq,actualJointBallBoundedCommutation]
  · rw [actualPhysicalBallProjection_homogeneous _ _ _ _ _ B h,actualPhysicalBoundedMultiplier_homogeneous _ _ _ _ _ _ _ B h]

theorem actualPhysicalBallIdempotent (n:ℕ) (hn:0<n) (r:ℝ) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    actualPhysicalBallProjection n hn r (actualPhysicalBallProjection n hn r g hg) (actualPhysicalBallL2 n hn r g hg)=actualPhysicalBallProjection n hn r g hg:=by
  funext B
  by_cases h:B.card=n
  · let A0:DegreeCloud n:=⟨⟨B,Finset.card_pos.mp (by rwa [h])⟩,h⟩
    let q:=actualJointOrbitEquiv n A0
    have he:jointPhysicalShift q.1 (jointIndexEquiv.symm (q.2))=B:=by
      change ((actualJointOrbitEquiv n).symm (q.1,q.2)).val.val=B
      change ((actualJointOrbitEquiv n).symm q).val.val=B
      rw [Equiv.symm_apply_apply]
    rw [←he,actualPhysicalBallProjection_orbit,actualPhysicalBallProjection_orbit,actualPhysicalBallJointSeq,actualJointBallIdempotent]
  · rw [actualPhysicalBallProjection_homogeneous _ _ _ _ _ B h,actualPhysicalBallProjection_homogeneous _ _ _ _ _ B h]

#print axioms actualPhysicalBallBoundedCommutation
#print axioms actualPhysicalBallIdempotent
end
end ASEPTwoPin
