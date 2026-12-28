import ASEPActualConveyorCommutatorGlobal
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

theorem actualDegreeBoundedCutoffTranslate (n:ℕ) (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1)
    (k:Fin 2→ℤ) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    actualDegreeBoundedCutoff n p hp hb (actualDiagonalCloudTranslate k g) (actualDiagonalCloudTranslate_l2 k g hg)=
      actualDiagonalCloudTranslate k (actualDegreeBoundedCutoff n p hp hb g hg):=by
  by_cases hn:0<n
  · simp only [actualDegreeBoundedCutoff,hn,dif_pos]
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
      rw [←he,actualPhysicalBoundedMultiplier_orbit,hseq,actualBoundedJointMultiplier_shift,actualJointShift_val]
      unfold actualDiagonalCloudTranslate
      change _=actualPhysicalBoundedMultiplier n hn p hp hb g hg (jointShiftCloud (-k) (jointShiftCloud (jointIndexEquiv.symm q.2) q.1.val.val.val))
      rw [jointShiftCloud_add,show jointIndexEquiv.symm q.2+ -k=jointIndexEquiv.symm q.2-k by abel]
      exact (actualPhysicalBoundedMultiplier_orbit n hn p hp hb g hg q.1 _).symm
    · rw [actualPhysicalBoundedMultiplier_homogeneous _ _ _ _ _ _ _ _ hc]
      unfold actualDiagonalCloudTranslate
      rw [actualPhysicalBoundedMultiplier_homogeneous _ _ _ _ _ _ _ _ (by rwa [jointShiftCloud_card])]
  · simp [actualDegreeBoundedCutoff,hn]

theorem actualDegreeBoundedCutoffDiagonalDifference (n:ℕ) (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1)
    (k:Fin 2→ℤ) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    actualDegreeBoundedCutoff n p hp hb (actualDiagonalCloudDifference k g) (actualDiagonalCloudDifference_l2 k g hg)=
      actualDiagonalCloudDifference k (actualDegreeBoundedCutoff n p hp hb g hg):=by
  unfold actualDiagonalCloudDifference
  have h:=actualDegreeBoundedCutoff_sub n p hp hb (actualDiagonalCloudTranslate k g) g (actualDiagonalCloudTranslate_l2 k g hg) hg
  change _= (fun B=>actualDiagonalCloudTranslate k (actualDegreeBoundedCutoff n p hp hb g hg) B-actualDegreeBoundedCutoff n p hp hb g hg B)
  change actualDegreeBoundedCutoff n p hp hb (fun B=>actualDiagonalCloudTranslate k g B-g B) (actualL2_sub _ _ (actualDiagonalCloudTranslate_l2 k g hg) hg)=_
  rw [h,actualDegreeBoundedCutoffTranslate]

#print axioms actualDegreeBoundedCutoffTranslate
#print axioms actualDegreeBoundedCutoffDiagonalDifference
end
end ASEPTwoPin
