import ASEPFiniteRangeActualTagCylinder
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000
theorem asepFiniteRangeTagAdjointDefect (ρ:ℝ) (z:Site) (hz:z≠0) (V W:Finset Site)
    (u v:Finset Site→ℂ) (hU:∀B,¬B⊆V→u B=0) (hV:∀B,¬B⊆W→v B=0):
    actualCylinderCoefficientInner u (asepFiniteRangeTagMark ρ z v)=
      actualCylinderCoefficientInner (asepFiniteRangeTagMark ρ (-z) u) v+
        actualCylinderCoefficientInner (fun B=>actualVacancyBlock ρ (squeezeSite (-z)) u B-
          actualVacancyBlock ρ (squeezeSite z) u B) v:=by
  let e:=asepFiniteRangePalmEquiv z
  let a:=squeezeSite z
  let b:=squeezeSite (-z)
  have hba:e.symm a=b:=(Equiv.symm_apply_eq e).2 (asepFiniteRangePalmEquivLanding z hz).symm
  unfold asepFiniteRangeTagMark
  rw [actualCylinderCoefficientInnerVacancySelfAdjoint ρ a V (W∪W.map e.toEmbedding) u _ hU (actualCylinderPermutationDifferenceSupport W e v hV)]
  unfold actualCylinderPermutationDifference
  rw [actualCylinderCoefficientInnerSubRight (insert a V) _ _ _ (actualVacancyCylinderSupport ρ V a u hU),
    actualCylinderCoefficientInnerPermutation]
  have hcov:actualCloudPermutation e.symm (actualVacancyBlock ρ a u)=
      actualVacancyBlock ρ b (actualCloudPermutation e.symm u):=by
    funext B
    have h:=(actualVacancyCloudPermutationCovariant ρ e.symm b u B)
    have hh:e.symm.symm b=a:=by rw [Equiv.symm_symm,←hba,e.apply_symm_apply]
    rw [hh] at h
    exact h.symm
  rw [hcov]
  rw [asepFiniteRangePalmEquivNeg,actualVacancyBlockSub]
  rw [actualCylinderCoefficientInnerSubLeft (insert b (V.map e.symm.toEmbedding)) (insert b V) _ _ _
    (actualVacancyCylinderSupport ρ _ b _ (actualCylinderPermutationSupport V e.symm u hU)) (actualVacancyCylinderSupport ρ V b u hU),
    actualCylinderCoefficientInnerSubLeft (insert b V) (insert a V) _ _ _ (actualVacancyCylinderSupport ρ V b u hU) (actualVacancyCylinderSupport ρ V a u hU)]
  abel

#print axioms asepFiniteRangeTagAdjointDefect
end
end ASEPTwoPin
