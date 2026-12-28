import ASEPActualVacancyGeneralLowQuantitative
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

theorem actualTaggedDifference_sub (j:TaggedShiftKind) (f g:Finset Site→ℂ):
    actualTaggedDifference j (fun B=>f B-g B)=(fun B=>actualTaggedDifference j f B-actualTaggedDifference j g B):=by
  funext B
  cases j <;> simp only [actualTaggedDifference,actualDiagonalCloudDifference,actualForwardTaggedDifference,actualForwardTaggedShift,
    actualReverseTaggedDifference,actualReverseTaggedShift] <;> ring

theorem actualVacancyBlock_sub (ρ:ℝ) (a:Site) (f g:Finset Site→ℂ):
    actualVacancyBlock ρ a (fun B=>f B-g B)=(fun B=>actualVacancyBlock ρ a f B-actualVacancyBlock ρ a g B):=by
  funext B
  by_cases h:a∈B
  · rw [actualVacancyBlock_occ ρ a _ B h,actualVacancyBlock_occ ρ a f B h,actualVacancyBlock_occ ρ a g B h]
    ring
  · rw [actualVacancyBlock_empty ρ a _ B h,actualVacancyBlock_empty ρ a f B h,actualVacancyBlock_empty ρ a g B h]
    ring

theorem actualGlobalLowTaggedOutput_sub (r:ℕ→ℝ) (j:TaggedShiftKind) (f g:ℕ→Finset Site→ℂ)
    (hf:∀n,Summable fun B=>‖f n B‖^2) (hg:∀n,Summable fun B=>‖g n B‖^2):
    actualGlobalLowTaggedOutput r j (fun n B=>f n B-g n B) (fun n=>actualL2_sub _ _ (hf n) (hg n))=
       (fun B=>actualGlobalLowTaggedOutput r j f hf B-actualGlobalLowTaggedOutput r j g hg B):=by
  funext B
  unfold actualGlobalLowTaggedOutput
  split_ifs with h
  · have he:actualTaggedDifference j (fun X=>f B.card X-g B.card X)=
       (fun X=>actualTaggedDifference j (f B.card) X-actualTaggedDifference j (g B.card) X):=actualTaggedDifference_sub j _ _
    generalize_proofs h₁ h₂ h₃
    have hp:∀ (u v:Finset Site→ℂ) (hu:Summable fun X=>‖u X‖^2) (hv:Summable fun X=>‖v X‖^2),u=v→actualPhysicalBallProjection B.card h (r B.card) u hu B=actualPhysicalBallProjection B.card h (r B.card) v hv B:=by
      intro u v hu hv huv;subst v;rfl
    rw [hp _ _ h₁ (actualL2_sub _ _ (actualTaggedDifference_l2 j _ (hf B.card)) (actualTaggedDifference_l2 j _ (hg B.card))) he]
    rw [actualPhysicalBallProjection_sub]
  · simp

#print axioms actualTaggedDifference_sub
#print axioms actualVacancyBlock_sub
#print axioms actualGlobalLowTaggedOutput_sub
end
end ASEPTwoPin
