import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

open Set Filter Finset
open scoped Topology BigOperators
namespace TaggedAlphaTwo

noncomputable def phase (θ A : ℝ) (n : ℕ) : ℂ :=
    ((θ*(n+1)/A : ℝ) : ℂ)*Complex.I

noncomputable def oneSidedJumpTerm (θ A : ℝ) (n : ℕ) : ℂ :=
    (Complex.exp (phase θ A n)-1-phase θ A n)/((n+1:ℝ)^3:ℂ)

noncomputable def quadraticRate (θ A : ℝ) : ℂ := (-θ^2/(2*A^2):ℝ)

theorem phase_norm (θ A : ℝ) (n : ℕ) (hA : 0<A) :
    ‖phase θ A n‖=|θ| * (n+1)/A := by
  unfold phase
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_mul,
    abs_of_pos hA,abs_of_nonneg (by positivity : 0≤(n:ℝ)+1)]

theorem second_order_exp_bound (z : ℂ) :
    ‖Complex.exp z-1-z-z^2/2‖≤‖z‖^3*Real.exp ‖z‖ := by
  simpa [Finset.sum_range_succ, Nat.factorial, sub_sub] using
    (Complex.norm_exp_sub_sum_le_norm_mul_exp z 3)

theorem phase_sq_half (θ A : ℝ) (n : ℕ) :
    (phase θ A n)^2/2=quadraticRate θ A*((n+1:ℝ)^2:ℂ) := by
  unfold phase quadraticRate
  push_cast
  rw [mul_pow,Complex.I_sq,div_pow]
  by_cases ha : (A:ℂ)=0
  · simp [ha]
  · field_simp

theorem term_error_small (θ A : ℝ) (n : ℕ) (hA : 0<A) (hn : (n:ℝ)+1≤A) :
    ‖oneSidedJumpTerm θ A n - quadraticRate θ A / ((n+1:ℝ):ℂ)‖ ≤
      |θ|^3*Real.exp |θ|/A^3 := by
  let m : ℝ := (n:ℝ)+1
  have hm : 0<m := by dsimp [m]; positivity
  have hr : ‖phase θ A n‖≤|θ| := by
    rw [phase_norm θ A n hA]
    exact (div_le_iff₀ hA).mpr (mul_le_mul_of_nonneg_left hn (abs_nonneg _))
  have hb := second_order_exp_bound (phase θ A n)
  have hdata : oneSidedJumpTerm θ A n - quadraticRate θ A / (m:ℂ) =
      (Complex.exp (phase θ A n)-1-phase θ A n-(phase θ A n)^2/2)/(m^3 : ℝ) := by
    rw [phase_sq_half θ A n]
    unfold oneSidedJumpTerm
    dsimp [m]
    push_cast
    have hm' := Complex.ofReal_ne_zero.mpr hm.ne'
    push_cast [m] at hm'
    field_simp [hm']
  rw [hdata,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (pow_pos hm _)]
  apply (div_le_iff₀ (pow_pos hm 3)).mpr
  have hb' := hb.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hr) (pow_nonneg (norm_nonneg _) 3))
  rw [phase_norm θ A n hA] at hb'
  convert hb' using 1 <;> dsimp [m] <;> ring

theorem term_tail_bound (θ A : ℝ) (n : ℕ) (hA : 0<A) (hn : A≤(n:ℝ)+1) :
    ‖oneSidedJumpTerm θ A n‖ ≤ (2+|θ|)/A/((n+1:ℝ)^2) := by
  have hn₀ : 0<(n:ℝ)+1 := by positivity
  have hz : ‖Complex.exp (phase θ A n)‖=1 := by
    unfold phase
    simp [Complex.norm_exp]
  have hh := (norm_sub_le (Complex.exp (phase θ A n)-1) (phase θ A n)).trans
    (add_le_add_right (norm_sub_le _ _) _)
  rw [hz,norm_one,phase_norm θ A n hA] at hh
  norm_num at hh
  unfold oneSidedJumpTerm
  simp only [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn₀]
  apply (div_le_iff₀ (pow_pos hn₀ 3)).mpr
  have hx : 1≤((n:ℝ)+1)/A := (le_div_iff₀ hA).mpr (by simpa using hn)
  have ht : 2+|θ| * ((n:ℝ)+1)/A≤(2+|θ|)*((n:ℝ)+1)/A := by
    rw [show (2+|θ|)*((n:ℝ)+1)/A = 2*(((n:ℝ)+1)/A)+|θ| * ((n:ℝ)+1)/A by ring]
    linarith only [hx]
  apply (hh.trans ht).trans_eq
  field_simp [hn₀.ne',hA.ne'] <;> ring

end TaggedAlphaTwo
