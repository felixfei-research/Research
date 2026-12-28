import ASEPActualVacancyHighInputFullStrong
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

theorem actualDegreeCutoffAgree (n:ℕ) (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1)
    (f g:Finset Site→ℂ) (hf:Summable fun B=>‖f B‖^2) (hg:Summable fun B=>‖g B‖^2)
    (he:∀B,B.card=n→f B=g B) (B:Finset Site) (h:B.card=n):
    actualDegreeBoundedCutoff n p hp hb f hf B=actualDegreeBoundedCutoff n p hp hb g hg B:=by
  unfold actualDegreeBoundedCutoff
  split_ifs with hn
  · let A0:DegreeCloud n:=⟨⟨B,Finset.card_pos.mp (by rwa [h])⟩,h⟩
    let q:=actualJointOrbitEquiv n A0
    have hh:jointPhysicalShift q.1 (jointIndexEquiv.symm (q.2))=B:=by
      change ((actualJointOrbitEquiv n).symm (q.1,q.2)).val.val=B
      change ((actualJointOrbitEquiv n).symm q).val.val=B
      rw [Equiv.symm_apply_apply]
    have hfg:physicalJointSeq n f hf q.1=physicalJointSeq n g hg q.1:=by
      apply lp.ext;funext t
      change f (jointPhysicalShift q.1 t)=g (jointPhysicalShift q.1 t)
      apply he
      unfold jointPhysicalShift
      rw [verticalShiftCloud_card,horizontalShiftCloud_card]
      exact q.1.val.property
    rw [←hh,actualPhysicalBoundedMultiplier_orbit,actualPhysicalBoundedMultiplier_orbit,hfg]
  · exact he B h

theorem actualLowTaggedPack_agree (r:ℕ→ℝ) (j:TaggedShiftKind) (u:ℕ→Finset Site→ℂ) (hu:∀n,Summable fun B=>‖u n B‖^2)
    (n:ℕ) (B:Finset Site) (h:B.card=n):
    actualLowTaggedDegree r j u hu n B=actualGlobalLowTaggedOutput r j u hu B:=by
  subst n
  unfold actualLowTaggedDegree actualLowDegreeOutput actualGlobalLowTaggedOutput
  split_ifs <;> rfl

theorem actualPackedVacancyDegree_agree (ρ:ℝ) (a:Site) (V:ℕ→Finset Site→ℂ) (g:Finset Site→ℂ)
    (he:∀n B,B.card=n→V n B=g B) (n:ℕ) (B:Finset Site) (h:B.card=n):
    actualVacancyDegreeOutput ρ a V n B=actualVacancyBlock ρ a g B:=by
  rw [←actualVacancyDegreeOutput_exact ρ a V n B h]
  have heq:(fun X=>V X.card X)=g:=by funext X;exact he X.card X rfl
  rw [heq]

theorem actualDegreeOutputSub (ρ:ℝ) (a:Site) (V W:ℕ→Finset Site→ℂ) (n:ℕ):
    actualVacancyDegreeOutput ρ a (fun m B=>V m B-W m B) n=
      (fun B=>actualVacancyDegreeOutput ρ a V n B-actualVacancyDegreeOutput ρ a W n B):=by
  funext B
  unfold actualVacancyDegreeOutput
  by_cases h:a∈B
  · simp [actualPinCreation,pinSlice,h,Finset.notMem_erase a B,Finset.insert_erase h]
    ring
  · simp [actualPinCreation,pinSlice,h]
    ring

theorem actualPackedCutoffLpCoe (p:ℕ→UnitTorus2→ℝ) (hp:∀n,Measurable (p n)) (hb:∀n z,0≤p n z∧p n z≤1)
    (g:GlobalCloudL2) (B:Finset Site):
    actualPackedCutoffLp p hp hb g B=actualDegreeBoundedCutoff B.card (p B.card) (hp B.card) (hb B.card) g
      (by simpa using (lp.memℓp g).summable (by norm_num)) B:=rfl

#print axioms actualDegreeCutoffAgree
#print axioms actualPackedVacancyDegree_agree
#print axioms actualDegreeOutputSub
end
end ASEPTwoPin
