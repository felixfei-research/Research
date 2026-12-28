import ASEPActualPalmVacancyOperatorAlgebra
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualPalmReverseTagKind (j:TaggedShiftKind):TaggedShiftKind:=
  match j with
  | .horizontalForward=>.horizontalReverse
  | .horizontalReverse=>.horizontalForward
  | .verticalForward=>.verticalReverse
  | .verticalReverse=>.verticalForward

theorem actualPalmReverseTagDirection (j:TaggedShiftKind):
    actualPalmDirection (actualPalmReverseTagKind j)= -actualPalmDirection j:=by cases j <;> rfl

theorem actualPalmReverseTagEquiv (j:TaggedShiftKind):
    actualPalmSiteEquiv (actualPalmReverseTagKind j)=(actualPalmSiteEquiv j).symm:=by
  cases j <;> apply Equiv.ext <;> intro a
  · rcases a with ⟨x,y⟩
    rfl
  · rcases a with ⟨x,y⟩
    rfl
  · rfl
  · rfl

def actualPalmTaggedMarkOperator (ρ:ℝ) (j:TaggedShiftKind) (g:Finset Site→ℂ):Finset Site→ℂ:=
  actualVacancyBlock ρ (squeezeSite (actualPalmDirection j)) (actualPalmTaggedDifference j g)

theorem actualPalmTaggedMarkAdjointDefect (ρ:ℝ) (j:TaggedShiftKind) (V W:Finset Site)
    (u v:Finset Site→ℂ) (hU:∀B,¬B⊆V→u B=0) (hV:∀B,¬B⊆W→v B=0):
    actualCylinderCoefficientInner u (actualPalmTaggedMarkOperator ρ j v)=
      actualCylinderCoefficientInner (actualPalmTaggedMarkOperator ρ (actualPalmReverseTagKind j) u) v+
        actualCylinderCoefficientInner (fun B=>actualVacancyBlock ρ (squeezeSite (-actualPalmDirection j)) u B-
          actualVacancyBlock ρ (squeezeSite (actualPalmDirection j)) u B) v:=by
  let e:=actualPalmSiteEquiv j
  let a:=squeezeSite (actualPalmDirection j)
  let b:=squeezeSite (-actualPalmDirection j)
  have hba:e.symm a=b:=(Equiv.symm_apply_eq e).2 (actualPalmSiteReverseLanding j).symm
  unfold actualPalmTaggedMarkOperator
  rw [actualCylinderCoefficientInnerVacancySelfAdjoint ρ a V (actualPalmTagSupport W j) u _ hU (actualPalmTagSupportExact W v hV j)]
  have hdiff:actualPalmTaggedDifference j v=fun B=>actualCloudPermutation e v B-v B:=funext (actualPalmTaggedDifferenceExact j v)
  rw [hdiff,actualCylinderCoefficientInnerSubRight (insert a V) _ _ _ (actualVacancyCylinderSupport ρ V a u hU),
    actualCylinderCoefficientInnerPermutation]
  have hcov:actualCloudPermutation e.symm (actualVacancyBlock ρ a u)=
      actualVacancyBlock ρ b (actualCloudPermutation e.symm u):=by
    funext B
    have h:=(actualVacancyCloudPermutationCovariant ρ e.symm b u B)
    have hh:e.symm.symm b=a:=by rw [Equiv.symm_symm,←hba,e.apply_symm_apply]
    rw [hh] at h
    exact h.symm
  rw [hcov]
  have hrev:actualPalmTaggedDifference (actualPalmReverseTagKind j) u=fun B=>actualCloudPermutation e.symm u B-u B:=by
    funext B;rw [actualPalmTaggedDifferenceExact,actualPalmReverseTagEquiv]
  rw [hrev,actualPalmReverseTagDirection,actualVacancyBlockSub]
  rw [actualCylinderCoefficientInnerSubLeft (insert b (V.map e.symm.toEmbedding)) (insert b V) _ _ _
    (actualVacancyCylinderSupport ρ _ b _ (actualCylinderPermutationSupport V e.symm u hU)) (actualVacancyCylinderSupport ρ V b u hU),
    actualCylinderCoefficientInnerSubLeft (insert b V) (insert a V) _ _ _ (actualVacancyCylinderSupport ρ V b u hU) (actualVacancyCylinderSupport ρ V a u hU)]
  abel

#print axioms actualPalmReverseTagEquiv
#print axioms actualPalmTaggedMarkAdjointDefect
end
end ASEPTwoPin
