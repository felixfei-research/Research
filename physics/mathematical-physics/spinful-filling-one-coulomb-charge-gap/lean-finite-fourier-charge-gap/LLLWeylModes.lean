import LLLGauge

open scoped BigOperators
namespace LLLCharge
noncomputable section

theorem root_norm (n : ℕ) : ‖root n‖ = 1 := by
  rw [root, Complex.norm_exp]
  have E : (2 * ↑Real.pi * Complex.I / (↑n + 1)).re = 0 := by
    simp [Complex.div_re, Complex.normSq]
  simpa [E]

theorem char_norm {n : ℕ} (i : Fin (n+1)) : ‖char i‖ = 1 := by
  simp [char, norm_pow, root_norm]

theorem conj_char {n : ℕ} (i : Fin (n+1)) :
    (starRingEnd ℂ) (char i) = char (-i) := by
  have hn : Complex.normSq (char i) = 1 := by
    rw [← Complex.sq_norm, char_norm, one_pow]
  have H : char i * (starRingEnd ℂ) (char i) = 1 := by
    rw [Complex.mul_conj, hn, Complex.ofReal_one]
  exact mul_left_cancel₀ (by
    intro h
    have E := char_norm i
    simp [h] at E) (H.trans (char_mul_neg i).symm)

def modePhase {n : ℕ} (j k s t : Fin (n+1)) : ℂ :=
  char (-k)^s.val * char t^j.val

theorem shifted_magnetic_mode {n : ℕ} (j k s t l r : Fin (n+1)) :
    shifted (magneticWeyl j k) s t l r =
      modePhase j k s t * magneticWeyl j k l r := by
  classical
  unfold shifted magneticWeyl modePhase
  by_cases h : r=l+k
  · have hr : r+t=l+t+k := by rw [h]; abel
    have hr' : l+k+t=l+t+k := by abel
    simp only [h,hr',if_true,sub_eq_add_neg]
    have e : l + -(l+k) = -k := by abel
    rw [e, char_add, mul_pow]
    ring
  · have hr : r+t≠l+t+k := by
      intro H
      apply h
      have E : l+t+k=l+k+t := by abel
      rw [E] at H
      exact add_right_cancel H
    simp [h,hr]

#print axioms shifted_magnetic_mode
end
end LLLCharge
