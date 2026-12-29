import ASEPActualPalmPinnedConveyorLowPair
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

theorem actualPhysicalBallTranslate (n:ℕ) (hn:0<n) (δ:ℝ)
  (k:Fin 2→ℤ) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
  actualPhysicalBallProjection n hn δ (actualDiagonalCloudTranslate k g) (actualDiagonalCloudTranslate_l2 k g hg)=
    actualDiagonalCloudTranslate k (actualPhysicalBallProjection n hn δ g hg):=by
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
    rw [←he,actualPhysicalBallProjection_orbit,hseq,actualBallProjectionShift,actualJointShift_val]
    unfold actualDiagonalCloudTranslate
    change _=actualPhysicalBallProjection n hn δ g hg (jointShiftCloud (-k) (jointShiftCloud (jointIndexEquiv.symm q.2) q.1.val.val.val))
    rw [jointShiftCloud_add,show jointIndexEquiv.symm q.2+ -k=jointIndexEquiv.symm q.2-k by abel]
    exact (actualPhysicalBallProjection_orbit n hn δ g hg q.1 _).symm
  · rw [actualPhysicalBallProjection_homogeneous _ _ _ _ _ _ hc]
    unfold actualDiagonalCloudTranslate
    rw [actualPhysicalBallProjection_homogeneous _ _ _ _ _ _ (by rwa [jointShiftCloud_card])]


#print axioms actualPhysicalBallTranslate
end
end ASEPTwoPin
