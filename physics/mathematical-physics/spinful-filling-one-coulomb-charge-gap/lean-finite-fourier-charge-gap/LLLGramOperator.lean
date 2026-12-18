import LLLLogWindow
import Mathlib.Algebra.Order.Chebyshev

open scoped BigOperators
namespace LLLCharge
noncomputable section

theorem entry_bound_to_action {J : ℕ} (A : Matrix (Fin J) (Fin J) ℂ)
    {ε : ℝ} (he : 0≤ε) (hA : ∀ i j, ‖A i j‖≤ε) (x : Fin J → ℂ) :
    (∑ i, ‖(Matrix.mulVec A x) i‖^2) ≤ ((J:ℝ)*ε)^2 * (∑ j, ‖x j‖^2) := by
  have step (i : Fin J) : ‖(Matrix.mulVec A x) i‖ ≤ ε*(∑ j, ‖x j‖) := by
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hA i j) (norm_nonneg _))
  calc
    _ ≤ ∑ _i : Fin J, (ε*(∑ j, ‖x j‖))^2 := Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (step i) _
    _ = (J:ℝ)*ε^2*(∑ j, ‖x j‖)^2 := by simp [nsmul_eq_mul,mul_pow,mul_assoc]
    _ ≤ (J:ℝ)*ε^2*((J:ℝ)*(∑ j, ‖x j‖^2)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j : Fin J => ‖x j‖))
    _ = _ := by ring

def actual_log_gram (C : ℝ) (M : ℕ) (L a : ℝ) :
    Matrix (Fin (logWindow C M)) (Fin (logWindow C M)) ℂ :=
  fun j l => actual_sampled_gram M L a j.val l.val

theorem actual_logarithmic_gram_action {C : ℝ} (hC : 0≤C) :
    ∀ᶠ M : ℕ in Filter.atTop, ∀ L a : ℝ, 0<a → a≤1 →
      (M:ℝ)*a=L → (M:ℝ)*a^2=2*Real.pi → ∀ x : Fin (logWindow C M) → ℂ,
      (∑ i, ‖(Matrix.mulVec (actual_log_gram C M L a-1) x) i‖^2) ≤
        (((logWindow C M:ℝ)*fullGramConstant/(M:ℝ)^7)^2) * (∑ j, ‖x j‖^2) := by
  filter_upwards [actual_logarithmic_window_gram hC] with M H
  intro L a ha ha' hML hMa x
  have E : ∀ j l : Fin (logWindow C M),
      ‖(actual_log_gram C M L a-1) j l‖ ≤ fullGramConstant/(M:ℝ)^7 := by
    intro j l
    have G := H j.val l.val j.isLt l.isLt a L ha ha' hML hMa
    rw [Matrix.sub_apply, actual_log_gram, Matrix.one_apply]
    have Z : (if j=l then (1:ℂ) else 0) = (((if j.val=l.val then 1 else 0):ℝ):ℂ) := by
      by_cases h : j=l
      · subst l; simp
      · have hk : j.val≠l.val := fun e => h (Fin.ext e)
        simp [h,hk]
    rw [Z,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact G
  have Hn := entry_bound_to_action (actual_log_gram C M L a-1)
    (div_nonneg fullGramConstant_nonneg (by positivity)) E x
  simpa [mul_div_assoc] using Hn

#print axioms actual_logarithmic_gram_action
end
end LLLCharge
