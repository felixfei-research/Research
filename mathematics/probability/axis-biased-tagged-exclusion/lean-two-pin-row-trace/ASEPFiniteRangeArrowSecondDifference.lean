import ASEPFiniteRangeNormalizedArrowStep
import ASEPActualPalmArrowSecondDifference
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def asepFiniteRangeArrowStepIterate (D:Finset Site) (p:Site→ℝ) (S:Site→Finset Site) (F:(Site→Bool)→ℂ):ℕ→(Site→Bool)→ℂ
  | 0 => F
  | n+1 => asepFiniteRangeFiniteArrowStep D p S (asepFiniteRangeArrowStepIterate D p S F n)

def asepFiniteRangeArrowStepDifference (D:Finset Site) (p:Site→ℝ) (S:Site→Finset Site) (F:(Site→Bool)→ℂ):=(asepFiniteRangeFiniteArrowStep D p S F)-F

def asepFiniteRangeArrowStepTaylorError (D:Finset Site) (p:Site→ℝ) (S:Site→Finset Site) (F:(Site→Bool)→ℂ) (n:ℕ) (η:Site→Bool):ℂ:=
  asepFiniteRangeArrowStepIterate D p S F n η-F η-(n:ℂ)*asepFiniteRangeArrowStepDifference D p S F η

theorem asepFiniteRangeArrowStepTaylorErrorSucc (D:Finset Site) (p:Site→ℝ) (S:Site→Finset Site) (F:(Site→Bool)→ℂ) (n:ℕ) (η:Site→Bool):
    asepFiniteRangeArrowStepTaylorError D p S F (n+1) η=
      asepFiniteRangeFiniteArrowStep D p S (asepFiniteRangeArrowStepTaylorError D p S F n) η+
      (n:ℂ)*asepFiniteRangeArrowStepDifference D p S (asepFiniteRangeArrowStepDifference D p S F) η:=by
  let H:= asepFiniteRangeArrowStepDifference D p S F
  have he:asepFiniteRangeArrowStepTaylorError D p S F n=
      (asepFiniteRangeArrowStepIterate D p S F n-F)- (fun η=>(n:ℂ)*H η):=rfl
  rw [he,asepFiniteRangeFiniteArrowStepSub,asepFiniteRangeFiniteArrowStepSub,asepFiniteRangeFiniteArrowStepScale]
  rw [asepFiniteRangeArrowStepTaylorError,asepFiniteRangeArrowStepIterate]
  simp only [Pi.sub_apply]
  change _=asepFiniteRangeFiniteArrowStep D p S (asepFiniteRangeArrowStepIterate D p S F n) η-asepFiniteRangeFiniteArrowStep D p S F η-
    (n:ℂ)*asepFiniteRangeFiniteArrowStep D p S H η+(n:ℂ)*(asepFiniteRangeFiniteArrowStep D p S H η-H η)
  change asepFiniteRangeFiniteArrowStep D p S (asepFiniteRangeArrowStepIterate D p S F n) η-F η-
    ((n+1:ℕ):ℂ)*(asepFiniteRangeFiniteArrowStep D p S F η-F η)=_
  unfold H asepFiniteRangeArrowStepDifference
  simp only [Pi.sub_apply,Nat.cast_add,Nat.cast_one]
  ring

theorem asepFiniteRangeArrowStepTaylorErrorBound (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (S:Site→Finset Site)
    (hR:0<asepFiniteRangeFiniteArrowRate D p S) (F:(Site→Bool)→ℂ) (M:ℝ)
    (hM:∀η,‖asepFiniteRangeArrowStepDifference D p S (asepFiniteRangeArrowStepDifference D p S F) η‖≤M) (n:ℕ) (η:Site→Bool):
    ‖asepFiniteRangeArrowStepTaylorError D p S F n η‖≤((n:ℝ)*((n:ℝ)-1)/2)*M:=by
  induction n generalizing η with
  | zero=>simp [asepFiniteRangeArrowStepTaylorError,asepFiniteRangeArrowStepIterate]
  | succ n ih=>
    rw [asepFiniteRangeArrowStepTaylorErrorSucc]
    calc
      _≤‖asepFiniteRangeFiniteArrowStep D p S (asepFiniteRangeArrowStepTaylorError D p S F n) η‖+
        ‖(n:ℂ)*asepFiniteRangeArrowStepDifference D p S (asepFiniteRangeArrowStepDifference D p S F) η‖:=norm_add_le _ _
      _≤((n:ℝ)*((n:ℝ)-1)/2)*M+(n:ℝ)*M:=add_le_add
        (asepFiniteRangeFiniteArrowStepContract D p hp S hR _ _ ih η)
        (by rw [norm_mul,Complex.norm_natCast];exact mul_le_mul_of_nonneg_left (hM η) (by positivity))
      _=_:=by push_cast;ring

#print axioms asepFiniteRangeArrowStepTaylorErrorSucc
#print axioms asepFiniteRangeArrowStepTaylorErrorBound
end
end ASEPTwoPin
