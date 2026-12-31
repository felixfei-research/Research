import RKUniform
import RK10

namespace RKFullPaper
open RKUniform
open scoped BigOperators
noncomputable section

def tenTableau : Tableau 10 := ⟨RK10.a, RK10.b, RK10.c, RK10.upper_zero⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem ten_stage_eq (t h : ℝ) (u : E) (f : ℝ → E → E) (i : Fin 10) :
    RKUniform.stage tenTableau t h u f i = RK10.Y t h u f i := by
  rw [RKUniform.stage, RK10.Y]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  split_ifs with hj
  · change RK10.a i j • f (t + RK10.c j * h) (RKUniform.stage tenTableau t h u f j) = _
    rw [ten_stage_eq t h u f j]
  · rfl
termination_by i.val

theorem ten_slope_eq (t h : ℝ) (u : E) (f : ℝ → E → E) (i : Fin 10) :
    RKUniform.slope tenTableau t h u f i = RK10.K t h u f i := by
  unfold RKUniform.slope RK10.K
  rw [ten_stage_eq]
  rfl

theorem ten_step_eq (t h : ℝ) (u : E) (f : ℝ → E → E) :
    RKUniform.step tenTableau t h u f = RK10.step t h u f := by
  unfold RKUniform.step RK10.step
  simp_rw [ten_slope_eq]
  rfl

end
end RKFullPaper
#print axioms RKFullPaper.ten_step_eq
