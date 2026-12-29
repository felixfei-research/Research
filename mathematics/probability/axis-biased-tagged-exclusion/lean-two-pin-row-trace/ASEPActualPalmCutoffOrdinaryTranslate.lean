import ASEPActualPalmFlatBulkSquaredCutoffZero
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualJointCutoffShift (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1) (k:Fin 2→ℤ) (u:JointOrbitSeq):
    actualBoundedJointMultiplier p hp hb (actualJointShift k u)=actualJointShift k (actualBoundedJointMultiplier p hp hb u):=by
  unfold actualBoundedJointMultiplier actualJointShift
  rw [jointMomentumSpectrum_inverse,jointMomentumSpectrum_inverse]
  apply congrArg jointSpectrumToOrbit
  apply Lp.ext
  filter_upwards [actualBoundedTorusMultiplier_ae p hp hb (jointSpectralShift k (jointMomentumSpectrum u)),
    jointSpectralShift_ae k (actualBoundedTorusMultiplier p hp hb (jointMomentumSpectrum u)),
    actualBoundedTorusMultiplier_ae p hp hb (jointMomentumSpectrum u),jointSpectralShift_ae k (jointMomentumSpectrum u)] with z h1 h2 h3 h4
  rw [h1,h2,h3,h4];ring


theorem actualPhysicalCutoffTranslate (n:ℕ) (hn:0<n) (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1)
  (k:Fin 2→ℤ) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
  actualPhysicalBoundedMultiplier n hn p hp hb (actualDiagonalCloudTranslate k g) (actualDiagonalCloudTranslate_l2 k g hg)=
    actualDiagonalCloudTranslate k (actualPhysicalBoundedMultiplier n hn p hp hb g hg):=by
  funext B
  by_cases hc:B.card=n
  · let B0:DegreeCloud n:=⟨⟨B,Finset.card_pos.mp (by rwa [hc])⟩,hc⟩
    let q:=actualJointOrbitEquiv n B0
    have he:jointPhysicalShift q.1 (jointIndexEquiv.symm (q.2))=B:=by
      change ((actualJointOrbitEquiv n).symm (q.1,q.2)).val.val=B
      change ((actualJointOrbitEquiv n).symm q).val.val=B
      rw [Equiv.symm_apply_apply]
    have hseq:physicalJointSeq n (actualDiagonalCloudTranslate k g) (actualDiagonalCloudTranslate_l2 k g hg) q.1=
      actualJointShift k (physicalJointSeq n g hg q.1):=by
      apply lp.ext;funext t
      rw [actualJointShift_val]
      change g (jointShiftCloud (-k) (jointPhysicalShift q.1 t))=g (jointPhysicalShift q.1 (t-k))
      unfold jointPhysicalShift
      change g (jointShiftCloud (-k) (jointShiftCloud t q.1.val.val.val))=g (jointShiftCloud (t-k) q.1.val.val.val)
      rw [jointShiftCloud_add,show t+ -k=t-k by abel]
    rw [←he,actualPhysicalBoundedMultiplier_orbit,hseq,actualJointCutoffShift p hp hb,actualJointShift_val]
    unfold actualDiagonalCloudTranslate
    change _=actualPhysicalBoundedMultiplier n hn p hp hb g hg (jointShiftCloud (-k) (jointShiftCloud (jointIndexEquiv.symm q.2) q.1.val.val.val))
    rw [jointShiftCloud_add,show jointIndexEquiv.symm q.2+ -k=jointIndexEquiv.symm q.2-k by abel]
    exact (actualPhysicalBoundedMultiplier_orbit n hn p hp hb g hg q.1 _).symm
  · rw [actualPhysicalBoundedMultiplier_homogeneous _ _ _ _ _ _ _ _ hc]
    unfold actualDiagonalCloudTranslate
    rw [actualPhysicalBoundedMultiplier_homogeneous _ _ _ _ _ _ _ _ (by rwa [jointShiftCloud_card])]


#print axioms actualPhysicalCutoffTranslate
end
end ASEPTwoPin
