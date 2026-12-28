import ASEPActualPalmVacancyDegreeCovariance
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
open Classical
set_option maxHeartbeats 1700000

def actualPalmConjugation (j:TaggedShiftKind):Fin 2→ℤ:=
  match j with
  | .horizontalForward=>0
  | .horizontalReverse=>0
  | .verticalForward=>jointIndex 0 1
  | .verticalReverse=>jointIndex 0 1

theorem actualTyInv_joint (B:Finset Site):tyInvCloud B=jointShiftCloud (-(jointIndex 0 1)) B:=by
  rw [tyInvCloud_verticalShift]
  unfold jointShiftCloud
  change verticalShiftCloud (-1) B=verticalShiftCloud (-1) (horizontalShiftCloud 0 B)
  rw [horizontalShiftCloud_zero]

theorem actualPalmTaggedTranslate (j:TaggedShiftKind) (g:Finset Site→ℂ):
    actualPalmTaggedDifference j g=
      actualDiagonalCloudTranslate (actualPalmConjugation j)
        (actualTaggedDifference (actualPalmConjugateKind j) (actualDiagonalCloudTranslate (-(actualPalmConjugation j)) g)):=by
  cases j
  · unfold actualPalmConjugation actualPalmConjugateKind actualPalmTaggedDifference
    simp only [neg_zero]
    have he:∀f:Finset Site→ℂ,actualDiagonalCloudTranslate 0 f=f:=by intro f;funext B;unfold actualDiagonalCloudTranslate;rw [neg_zero,jointShiftCloud_zero']
    rw [he,he]
  · unfold actualPalmConjugation actualPalmConjugateKind actualPalmTaggedDifference
    simp only [neg_zero]
    have he:∀f:Finset Site→ℂ,actualDiagonalCloudTranslate 0 f=f:=by intro f;funext B;unfold actualDiagonalCloudTranslate;rw [neg_zero,jointShiftCloud_zero']
    rw [he,he]
  · funext B
    rw [actualPalmNorthConjugacy]
    unfold actualPalmConjugation actualPalmConjugateKind actualDiagonalCloudTranslate
    simp_rw [neg_neg,←tyCloud_joint,←actualTyInv_joint]
  · funext B
    rw [actualPalmSouthConjugacy]
    unfold actualPalmConjugation actualPalmConjugateKind actualDiagonalCloudTranslate
    simp_rw [neg_neg,←tyCloud_joint,←actualTyInv_joint]

theorem actualPalmTaggedDifference_l2 (j:TaggedShiftKind) (g:Finset Site→ℂ)
    (hg:Summable fun B=>‖g B‖^2):Summable fun B=>‖actualPalmTaggedDifference j g B‖^2:=by
  rw [actualPalmTaggedTranslate]
  exact actualDiagonalCloudTranslate_l2 _ _ (actualTaggedDifference_l2 _ _ (actualDiagonalCloudTranslate_l2 _ _ hg))

def actualPalmFullTaggedCoefficients (j:TaggedShiftKind) (u:ℕ→Finset Site→ℂ) (B:Finset Site):ℂ:=
  actualPalmTaggedDifference j (u B.card) B

theorem actualPalmFullTaggedTranslate (j:TaggedShiftKind) (u:ℕ→Finset Site→ℂ):
    actualPalmFullTaggedCoefficients j u=
      actualDiagonalCloudTranslate (actualPalmConjugation j)
        (actualFullTaggedCoefficients (actualPalmConjugateKind j)
          (fun n=>actualDiagonalCloudTranslate (-(actualPalmConjugation j)) (u n))):=by
  funext B
  unfold actualPalmFullTaggedCoefficients actualFullTaggedCoefficients actualDiagonalCloudTranslate
  dsimp only
  rw [jointShiftCloud_card,actualPalmTaggedTranslate]
  rfl

theorem actualVacancyBlockTranslate (ρ:ℝ) (a:Site) (k:Fin 2→ℤ) (f:Finset Site→ℂ):
    actualVacancyBlock ρ a (actualDiagonalCloudTranslate k f)=
      actualDiagonalCloudTranslate k (actualVacancyBlock ρ (jointSiteShiftEquiv (-k) a) f):=by
  funext B
  have he:actualDiagonalCloudTranslate k f=actualCloudPermutation (jointSiteShiftEquiv (-k)).symm f:=
    funext (actualDiagonalCloudTranslatePermutation k f)
  rw [he,actualVacancyCloudPermutationCovariant,actualDiagonalCloudTranslatePermutation]
  rfl

theorem actualPalmFullVacancyTranslate (ρ:ℝ) (a:Site) (j:TaggedShiftKind) (u:ℕ→Finset Site→ℂ):
    actualVacancyBlock ρ a (actualPalmFullTaggedCoefficients j u)=
      actualDiagonalCloudTranslate (actualPalmConjugation j)
        (actualVacancyBlock ρ (jointSiteShiftEquiv (-(actualPalmConjugation j)) a)
          (actualFullTaggedCoefficients (actualPalmConjugateKind j)
            (fun n=>actualDiagonalCloudTranslate (-(actualPalmConjugation j)) (u n)))):=by
  rw [actualPalmFullTaggedTranslate,actualVacancyBlockTranslate]

#print axioms actualPalmTaggedTranslate
#print axioms actualPalmFullVacancyTranslate
end
end ASEPTwoPin
