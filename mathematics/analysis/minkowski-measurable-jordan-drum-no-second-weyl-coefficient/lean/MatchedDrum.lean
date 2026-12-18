import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
namespace MatchedDrum
def innerTube (w t : ℝ) : ℝ :=
  w - max (1 - 2*t) 0 * max (w - 2*t) 0

theorem tube_match (t : ℝ) : innerTube 1 t + innerTube 3 t = 2 * innerTube 2 t := by
  by_cases h : t ≤ 1/2
  · have h₁ : 0 ≤ 1 - 2*t := by linarith
    have h₂ : 0 ≤ 2 - 2*t := by linarith
    have h₃ : 0 ≤ 3 - 2*t := by linarith
    simp only [innerTube, max_eq_left h₁, max_eq_left h₂, max_eq_left h₃]
    ring
  · have h₁ : 1 - 2*t ≤ 0 := by linarith [lt_of_not_ge h]
    simp [innerTube, max_eq_right h₁]; norm_num

/-- Positive lattice modes below the normalized cutoff 6/5. The inequality
is cleared by the positive denominator 5*w*w. -/
def mode (w m n : ℕ) : Prop :=
  1 ≤ m ∧ 1 ≤ n ∧ 5*m*m + 5*n*n*w*w ≤ 6*w*w

theorem width_three_iff (m n : ℕ) : mode 3 m n ↔ m = 1 ∧ n = 1 := by
  constructor
  · rintro ⟨hm, hn, h⟩
    have hn' : n = 1 := by
      by_contra hh
      have h₂ : 2 ≤ n := by omega
      have h₄ := Nat.mul_le_mul h₂ h₂
      nlinarith
    subst n
    have hm' : m = 1 := by
      by_contra hh
      have h₂ : 2 ≤ m := by omega
      have h₄ := Nat.mul_le_mul h₂ h₂
      nlinarith
    exact ⟨hm', rfl⟩
  · rintro ⟨rfl, rfl⟩
    unfold mode
    decide

theorem width_one_empty (m n : ℕ) : ¬ mode 1 m n := by
  rintro ⟨hm, hn, h⟩
  have ha := Nat.mul_le_mul hm hm
  have hb := Nat.mul_le_mul hn hn
  nlinarith

theorem width_two_empty (m n : ℕ) : ¬ mode 2 m n := by
  rintro ⟨hm, hn, h⟩
  have ha := Nat.mul_le_mul hm hm
  have hb := Nat.mul_le_mul hn hn
  nlinarith

theorem finite_counterexample :
    (∀ t, innerTube 1 t + innerTube 3 t = 2 * innerTube 2 t) ∧
    (∀ m n, mode 3 m n ↔ m = 1 ∧ n = 1) ∧
    (∀ m n, ¬ mode 1 m n) ∧ (∀ m n, ¬ mode 2 m n) :=
  ⟨tube_match,width_three_iff,width_one_empty,width_two_empty⟩
theorem mode_iff_eigenlist (w m n : ℕ) (hw : 0 < w) :
    mode w m n ↔ 1 ≤ m ∧ 1 ≤ n ∧
      ((m : ℝ) / (w : ℝ))^2 + (n : ℝ)^2 ≤ 6/5 := by
  have hw' : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw
  have hid : ((m : ℝ) / (w : ℝ))^2 + (n : ℝ)^2 =
      ((m : ℝ)^2 + (n : ℝ)^2 * (w : ℝ)^2) / (w : ℝ)^2 := by
    field_simp
  unfold mode
  rw [hid, div_le_iff₀ (pow_pos hw' _)]
  apply and_congr_right'
  apply and_congr_right'
  constructor
  · intro h
    have hh : (5:ℝ)*(m:ℝ)*m + 5*(n:ℝ)*n*w*w ≤ 6*(w:ℝ)*w := by exact_mod_cast h
    nlinarith
  · intro h
    have hh : (5:ℝ)*(m:ℝ)*m + 5*(n:ℝ)*n*w*w ≤ 6*(w:ℝ)*w := by nlinarith
    exact_mod_cast hh

#print axioms mode_iff_eigenlist
#print axioms finite_counterexample
end MatchedDrum
