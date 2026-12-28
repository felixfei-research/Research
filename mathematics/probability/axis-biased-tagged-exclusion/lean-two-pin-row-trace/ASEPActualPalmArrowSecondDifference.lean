import ASEPActualPalmNormalizedArrowStep
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualPalmArrowStepIterate (p:Fin 4→ℝ) (S:Fin 4→Finset Site) (F:(Site→Bool)→ℂ):ℕ→(Site→Bool)→ℂ
  | 0 => F
  | n+1 => actualPalmFiniteArrowStep p S (actualPalmArrowStepIterate p S F n)

def actualPalmArrowStepDifference (p:Fin 4→ℝ) (S:Fin 4→Finset Site) (F:(Site→Bool)→ℂ):=(actualPalmFiniteArrowStep p S F)-F

def actualPalmArrowStepTaylorError (p:Fin 4→ℝ) (S:Fin 4→Finset Site) (F:(Site→Bool)→ℂ) (n:ℕ) (η:Site→Bool):ℂ:=
  actualPalmArrowStepIterate p S F n η-F η-(n:ℂ)*actualPalmArrowStepDifference p S F η

theorem actualPalmArrowStepTaylorErrorSucc (p:Fin 4→ℝ) (S:Fin 4→Finset Site) (F:(Site→Bool)→ℂ) (n:ℕ) (η:Site→Bool):
    actualPalmArrowStepTaylorError p S F (n+1) η=
      actualPalmFiniteArrowStep p S (actualPalmArrowStepTaylorError p S F n) η+
      (n:ℂ)*actualPalmArrowStepDifference p S (actualPalmArrowStepDifference p S F) η:=by
  let D:=actualPalmArrowStepDifference p S F
  have he:actualPalmArrowStepTaylorError p S F n=
      (actualPalmArrowStepIterate p S F n-F)- (fun η=>(n:ℂ)*D η):=rfl
  rw [he,actualPalmFiniteArrowStepSub,actualPalmFiniteArrowStepSub,actualPalmFiniteArrowStepScale]
  rw [actualPalmArrowStepTaylorError,actualPalmArrowStepIterate]
  simp only [Pi.sub_apply]
  change _=actualPalmFiniteArrowStep p S (actualPalmArrowStepIterate p S F n) η-actualPalmFiniteArrowStep p S F η-
    (n:ℂ)*actualPalmFiniteArrowStep p S D η+(n:ℂ)*(actualPalmFiniteArrowStep p S D η-D η)
  change actualPalmFiniteArrowStep p S (actualPalmArrowStepIterate p S F n) η-F η-
    ((n+1:ℕ):ℂ)*(actualPalmFiniteArrowStep p S F η-F η)=_
  unfold D actualPalmArrowStepDifference
  simp only [Pi.sub_apply,Nat.cast_add,Nat.cast_one]
  ring

theorem actualPalmArrowStepTaylorErrorBound (p:Fin 4→ℝ) (hp:∀i,0≤p i) (S:Fin 4→Finset Site)
    (hR:0<actualPalmFiniteArrowRate p S) (F:(Site→Bool)→ℂ) (M:ℝ)
    (hM:∀η,‖actualPalmArrowStepDifference p S (actualPalmArrowStepDifference p S F) η‖≤M) (n:ℕ) (η:Site→Bool):
    ‖actualPalmArrowStepTaylorError p S F n η‖≤((n:ℝ)*((n:ℝ)-1)/2)*M:=by
  induction n generalizing η with
  | zero=>simp [actualPalmArrowStepTaylorError,actualPalmArrowStepIterate]
  | succ n ih=>
    rw [actualPalmArrowStepTaylorErrorSucc]
    calc
      _≤‖actualPalmFiniteArrowStep p S (actualPalmArrowStepTaylorError p S F n) η‖+
        ‖(n:ℂ)*actualPalmArrowStepDifference p S (actualPalmArrowStepDifference p S F) η‖:=norm_add_le _ _
      _≤((n:ℝ)*((n:ℝ)-1)/2)*M+(n:ℝ)*M:=add_le_add
        (actualPalmFiniteArrowStepContract p hp S hR _ _ ih η)
        (by rw [norm_mul,Complex.norm_natCast];exact mul_le_mul_of_nonneg_left (hM η) (by positivity))
      _=_:=by push_cast;ring

#print axioms actualPalmArrowStepTaylorErrorSucc
#print axioms actualPalmArrowStepTaylorErrorBound
end
end ASEPTwoPin
