import RKUnifiedPhysicalTableau
import RKClockHistory
import RKPartAHistory
open scoped BigOperators
namespace RKFullPaper
open RKUniform
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def clockTableau {n} (A : Tableau n) : RKClockHistory.Tableau n := ⟨A.a,A.b,A.c,A.explicit⟩
def fromclockTableau {n} (A : RKClockHistory.Tableau n) : Tableau n := ⟨A.a,A.b,A.c,A.explicit⟩
@[simp] theorem clock_tableau_roundtrip {n} (A : RKClockHistory.Tableau n) : clockTableau (fromclockTableau A)=A := by cases A; rfl

theorem clock_stage_eq {n} (A : Tableau n) (t h : ℝ) (u : E) (f : ℝ → E → E) (i : Fin n) :
    RKClockHistory.stage (clockTableau A) t h u f i = RKUniform.stage A t h u f i := by
  rw [RKClockHistory.stage, RKUniform.stage]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  split_ifs with hj
  · change A.a i j • f (t+A.c j*h) (RKClockHistory.stage (clockTableau A) t h u f j) = _
    rw [clock_stage_eq A t h u f j]
  · rfl
termination_by i.val

theorem clock_slope_eq {n} (A : Tableau n) (t h : ℝ) (u : E) (f : ℝ → E → E) (i : Fin n) :
    RKClockHistory.slope (clockTableau A) t h u f i = RKUniform.slope A t h u f i := by
  unfold RKClockHistory.slope RKUniform.slope
  rw [clock_stage_eq]
  rfl

theorem clock_step_eq {n} (A : Tableau n) (t h : ℝ) (u : E) (f : ℝ → E → E) :
    RKClockHistory.step (clockTableau A) t h u f = RKUniform.step A t h u f := by
  unfold RKClockHistory.step RKUniform.step
  simp_rw [clock_slope_eq]
  rfl

def partATableau {n} (A : Tableau n) : RKPartAHistory.Tableau n := ⟨A.a,A.b,A.c,A.explicit⟩
def frompartATableau {n} (A : RKPartAHistory.Tableau n) : Tableau n := ⟨A.a,A.b,A.c,A.explicit⟩
@[simp] theorem partA_tableau_roundtrip {n} (A : RKPartAHistory.Tableau n) : partATableau (frompartATableau A)=A := by cases A; rfl

theorem partA_stage_eq {n} (A : Tableau n) (t h : ℝ) (u : E) (f : ℝ → E → E) (i : Fin n) :
    RKPartAHistory.stage (partATableau A) t h u f i = RKUniform.stage A t h u f i := by
  rw [RKPartAHistory.stage, RKUniform.stage]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  split_ifs with hj
  · change A.a i j • f (t+A.c j*h) (RKPartAHistory.stage (partATableau A) t h u f j) = _
    rw [partA_stage_eq A t h u f j]
  · rfl
termination_by i.val

theorem partA_slope_eq {n} (A : Tableau n) (t h : ℝ) (u : E) (f : ℝ → E → E) (i : Fin n) :
    RKPartAHistory.slope (partATableau A) t h u f i = RKUniform.slope A t h u f i := by
  unfold RKPartAHistory.slope RKUniform.slope
  rw [partA_stage_eq]
  rfl

theorem partA_step_eq {n} (A : Tableau n) (t h : ℝ) (u : E) (f : ℝ → E → E) :
    RKPartAHistory.step (partATableau A) t h u f = RKUniform.step A t h u f := by
  unfold RKPartAHistory.step RKUniform.step
  simp_rw [partA_slope_eq]
  rfl
end
end RKFullPaper
#print axioms RKFullPaper.clock_step_eq
#print axioms RKFullPaper.partA_step_eq
