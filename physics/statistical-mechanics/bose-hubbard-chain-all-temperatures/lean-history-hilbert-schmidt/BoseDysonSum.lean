import BoseDysonSimplex
import BoseHeatBound

open scoped BigOperators Matrix Matrix.Norms.Operator
open Set MeasureTheory intervalIntegral
noncomputable section
namespace BoseTransfer
set_option maxHeartbeats 1200000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def fullDysonTerm (A B : Mat ι) : ℕ → ℝ → Mat ι
  | 0 => matExp A
  | n+1 => fun T => ∫ t in 0..T,matExp A (T-t)*B*(fullDysonTerm A B n t)

theorem fullTerm_cont (A B : Mat ι) (n : ℕ) :
    Continuous (fullDysonTerm A B n) := by
  induction n with
  | zero => exact matExp_continuous A
  | succ n ih =>
    have hc : Continuous (Function.uncurry (fun T t : ℝ => matExp A (T-t)*B*
        fullDysonTerm A B n t)) := by
      exact (((matExp_continuous A).comp (continuous_fst.sub continuous_snd)).mul continuous_const).mul
        (ih.comp continuous_snd)
    exact continuous_parametric_intervalIntegral_of_continuous (μ:=volume) hc continuous_id

theorem simplexTerm_eq_full (A B : Mat ι) (n : ℕ) (T : ℝ) (hT : 0 ≤ T) :
    simplexTerm A B n T = fullDysonTerm A B n T := by
  induction n generalizing T with
  | zero => exact simplexTerm_zero A B T
  | succ n ih =>
    rw [simplexTerm_recursive A B n T hT,fullDysonTerm]
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc 0 T := by simpa [uIcc_of_le hT] using ht
    dsimp only
    rw [ih t ht'.1]

theorem sum_fullTerm_eq_iter (A B : Mat ι) (n : ℕ) (T : ℝ) :
    (∑ j ∈ Finset.range (n+1), fullDysonTerm A B j T) = duhamel_iter_partial A B n T := by
  induction n generalizing T with
  | zero => simp [duhamel_iter_partial,fullDysonTerm]
  | succ n ih =>
    rw [Finset.sum_range_succ', duhamel_iter_partial]
    simp only [fullDysonTerm,add_comm (∑ _ ∈ _, _) (matExp A T)]
    congr 1
    rw [← intervalIntegral.integral_finset_sum]
    · apply intervalIntegral.integral_congr
      intro t ht
      dsimp only
      rw [← ih,Finset.mul_sum]
    · intro i hi
      exact ((((matExp_continuous A).comp (continuous_const.sub continuous_id)).mul continuous_const).mul
        (fullTerm_cont A B i)).intervalIntegrable _ _

theorem physical_simplex_partial_le (A B : Mat ι) (hA : ∀ i j,i ≠ j → 0 ≤ A i j)
    (hB : EntryNonneg B) (n : ℕ) (T : ℝ) (hT : 0 ≤ T) :
    EntryLE (∑ j ∈ Finset.range (n+1), simplexTerm A B j T) (matExp (A+B) T) := by
  simp_rw [simplexTerm_eq_full A B _ T hT]
  rw [sum_fullTerm_eq_iter]
  exact duhamel_partial_le_exp A B hA hB n T hT

end BoseTransfer
