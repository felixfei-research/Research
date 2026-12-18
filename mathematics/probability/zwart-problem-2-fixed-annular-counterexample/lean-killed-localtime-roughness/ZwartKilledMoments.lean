import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
namespace ZwartRough

def markedStep (A δ b : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (-A*v.1+(A+δ-b)*v.2, -A*v.1+(A+δ)*v.2)

def markedIter (A δ b : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1,1)
  | n+1 => markedStep A δ b (markedIter A δ b n)

theorem matrix_first (A δ b : ℝ) : (markedIter A δ b 1).1 = δ-b := by
  simp [markedIter,markedStep] <;> ring

theorem matrix_second (A δ b : ℝ) :
    (markedIter A δ b 2).1 = A*b+δ*(δ-b) := by
  simp only [markedIter,markedStep]
  ring

theorem matrix_fourth (A δ b : ℝ) :
    (markedIter A δ b 4).1 =
      (δ^3+2*A*b*δ)*(δ-b)+(A*b*δ^2+A^2*b^2) := by
  simp only [markedIter,markedStep]
  ring

theorem var_formula (A δ b : ℝ) :
    2*(markedIter A δ b 2).1-(markedIter A δ b 1).1^2 = 2*A*b+δ^2-b^2 := by
  rw [matrix_first,matrix_second]
  ring

theorem var_lower {A δ b : ℝ} (hb : 0 ≤ b) (hAb : b ≤ A) :
    A*b ≤ 2*(markedIter A δ b 2).1-(markedIter A δ b 1).1^2 := by
  rw [var_formula]
  nlinarith [mul_nonneg (sub_nonneg.mpr hAb) hb, sq_nonneg δ]

theorem fourth_upper_abs {A δ b : ℝ} (hA : 0≤A) (hb : 0≤b) (hAb : b≤A)
    (hδ : |δ|≤b) : (markedIter A δ b 4).1 ≤ 8*A^2*b^2 := by
  rw [matrix_fourth]
  have hδb : |δ-b|≤2*b := calc
    |δ-b| ≤ |δ|+|b| := abs_sub _ _
    _ ≤ 2*b := by rw [abs_of_nonneg hb]; linarith
  have hδs : δ^2≤b^2 := by
    rw [←sq_abs δ]
    exact pow_le_pow_left₀ (abs_nonneg _) hδ _
  have hδc : |δ|^3≤b^3 := pow_le_pow_left₀ (abs_nonneg _) hδ _
  have hAbδ : |2*A*b*δ| ≤ 2*A*b*b := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤2*A*b)]
    exact mul_le_mul_of_nonneg_left hδ (by positivity)
  have hδtot : |δ^3+2*A*b*δ|≤b^3+2*A*b*b := calc
    _ ≤ |δ^3|+|2*A*b*δ| := abs_add_le _ _
    _ ≤ _ := by rw [abs_pow]; exact add_le_add hδc hAbδ
  calc
     _ ≤ |(δ^3+2*A*b*δ)*(δ-b)| + (A*b*δ^2+A^2*b^2) := by
       gcongr; exact le_abs_self _
     _ ≤ (b^3+2*A*b*b)*(2*b) + (A*b*b^2+A^2*b^2) := by
       rw [abs_mul]
       gcongr
     _ ≤ _ := by
       have h1 : b^4≤A^2*b^2 := by
         calc b^4 = b^2*b^2 := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb hAb _) (by positivity)
       have h2 : A*b^3≤A^2*b^2 := by
         calc A*b^3 = (A*b^2)*b := by ring
              _ ≤ (A*b^2)*A := mul_le_mul_of_nonneg_left hAb (by positivity)
              _ = _ := by ring
       nlinarith
end ZwartRough
