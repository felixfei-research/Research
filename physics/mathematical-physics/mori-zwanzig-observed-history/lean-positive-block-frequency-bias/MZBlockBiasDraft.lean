import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

namespace MZBlockBias

/-- One-step error of the actual positive-block rational multiplier. -/
theorem rational_step_error (u : ℂ) (hu : ‖u‖ ≤ 1)
    (hne : 1 + u ≠ 0) :
    ‖(1 + u)⁻¹ - Complex.exp (-u)‖ ≤
      ‖1 + u‖⁻¹ * ‖Complex.exp (-u)‖ * ‖u‖ ^ 2 := by
  have he : Complex.exp u * Complex.exp (-u) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hi : (1 + u)⁻¹ * (1 + u) = 1 := inv_mul_cancel₀ hne
  have h : (1 + u)⁻¹ - Complex.exp (-u) =
      (1 + u)⁻¹ * Complex.exp (-u) * (Complex.exp u - 1 - u) := by
    calc
      _ = (1+u)⁻¹ * (Complex.exp u * Complex.exp (-u)) -
          ((1+u)⁻¹ * (1+u)) * Complex.exp (-u) := by rw [he, hi, mul_one, one_mul]
      _ = _ := by ring
  rw [h, norm_mul, norm_mul, norm_inv]
  exact mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_sub_id_le hu) (by positivity)

theorem power_step_error (a b : ℂ) (V : ℝ)
    (ha : ‖a‖ ≤ V) (hb : ‖b‖ ≤ V) :
    ∀ k : ℕ, ‖a^(k+1) - b^(k+1)‖ ≤
      ((k+1 : ℕ) : ℝ) * ‖a-b‖ * V^k := by
  have hV : 0 ≤ V := (norm_nonneg a).trans ha
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show k+1+1 = k+1+1 by rfl, pow_succ a, pow_succ b]
    have hsplit : a^(k+1)*a - b^(k+1)*b =
        (a^(k+1)-b^(k+1))*a+b^(k+1)*(a-b) := by ring
    rw [hsplit]
    calc
      _ ≤ ‖(a^(k+1)-b^(k+1))*a‖+‖b^(k+1)*(a-b)‖ := norm_add_le _ _
      _ ≤ (((k+1 : ℕ) : ℝ)*‖a-b‖*V^k)*V + V^(k+1)*‖a-b‖ := by
        rw [norm_mul, norm_mul, norm_pow]
        exact add_le_add (mul_le_mul ih ha (norm_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg b) hb _) (norm_nonneg _))
      _ = _ := by push_cast; rw [pow_succ V k]; ring

theorem inverse_step_growth (u : ℂ) (x : ℝ)
    (hx : 0 ≤ x) (hx' : x ≤ 1/4) (hu : -(3/4)*x ≤ u.re) :
    1+u ≠ 0 ∧ ‖(1+u)⁻¹‖ ≤ Real.exp x := by
  have hre : 1-(3/4)*x ≤ (1+u).re := by
    simp only [Complex.add_re, Complex.one_re]; linarith
  have hnorm : 1-(3/4)*x ≤ ‖1+u‖ :=
    hre.trans (Complex.re_le_norm _)
  have hp : 0 < ‖1+u‖ := by linarith
  have hn : 1+u ≠ 0 := norm_pos_iff.mp hp
  have hx'' : |(-x)| ≤ 1 := by rw [abs_neg, abs_of_nonneg hx]; linarith
  have hsub := (le_abs_self (Real.exp (-x) - 1 - (-x))).trans
    (Real.abs_exp_sub_one_sub_id_le hx'')
  have hsq : x*x ≤ x*(1/4) := mul_le_mul_of_nonneg_left hx' hx
  have hexp : Real.exp (-x) ≤ ‖1+u‖ := by nlinarith
  refine ⟨hn, ?_⟩
  rw [Real.exp_neg] at hexp
  rw [norm_inv]
  exact (inv_le_comm₀ hp (Real.exp_pos x)).mpr hexp

theorem rational_weight_bias (u : ℂ) (x : ℝ)
    (hx : 0 ≤ x) (hx' : x ≤ 1/4) (hu : -(3/4)*x ≤ u.re) (hu' : ‖u‖ ≤ 1)
    (k : ℕ) :
    ‖(1+u)⁻¹^(k+1) - Complex.exp (-u)^k‖ ≤
      ((k : ℝ)*‖u‖^2+‖u‖)*Real.exp (x*((k : ℝ)+2)) := by
  obtain ⟨hne,hb⟩ := inverse_step_growth u x hx hx' hu
  let b : ℂ := (1+u)⁻¹
  let a : ℂ := Complex.exp (-u)
  have ha : ‖a‖ ≤ Real.exp x := by
    dsimp [a]; rw [Complex.norm_exp, Complex.neg_re]
    apply Real.exp_le_exp.mpr
    linarith
  have hba : ‖b-a‖ ≤ Real.exp x * Real.exp x * ‖u‖^2 :=
    (rational_step_error u hu' hne).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul (by simpa only [norm_inv] using hb) ha (norm_nonneg _) (Real.exp_nonneg _))
        (by positivity))
  have h1 : ‖b-1‖ ≤ Real.exp x * ‖u‖ := by
    have ht : b-1 = -(b*u) := by
      have ht' : b * (1+u) = 1 := inv_mul_cancel₀ hne
      rw [mul_add, mul_one] at ht'
      linear_combination ht'
    rw [ht, norm_neg, norm_mul]
    exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
  have hpow (m : ℕ) : ‖a^m‖ ≤ Real.exp x ^m := by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) ha _
  have he (m : ℕ) : Real.exp x ^m = Real.exp (x*(m : ℝ)) := by
    rw [← Real.exp_nat_mul]; congr 1 <;> ring
  cases k with
  | zero =>
    simp only [Nat.zero_add, pow_one, pow_zero, Nat.cast_zero, zero_mul, zero_add]
    have hex : Real.exp x ≤ Real.exp (x*(0+2)) := Real.exp_le_exp.mpr (by linarith)
    simpa [mul_comm] using h1.trans (mul_le_mul_of_nonneg_right hex (norm_nonneg u))
  | succ k =>
    change ‖b^(k+1+1)-a^(k+1)‖ ≤ _
    have hsplit : b^(k+1+1)-a^(k+1) =
        (b^(k+1)-a^(k+1))*b + a^(k+1)*(b-1) := by rw [pow_succ b (k+1)]; ring
    rw [hsplit]
    calc
      _ ≤ ‖(b^(k+1)-a^(k+1))*b‖+‖a^(k+1)*(b-1)‖ := norm_add_le _ _
      _ ≤ ((k+1 : ℕ) : ℝ)*(Real.exp x * Real.exp x * ‖u‖^2)*
          Real.exp x ^ k * Real.exp x + Real.exp x ^(k+1)*(Real.exp x*‖u‖) := by
        rw [norm_mul,norm_mul]
        apply add_le_add
        · apply mul_le_mul _ hb (norm_nonneg b) (by positivity)
          exact (power_step_error b a (Real.exp x) hb ha k).trans
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hba (by positivity)) (by positivity))
        · exact mul_le_mul (hpow (k+1)) h1 (norm_nonneg _) (by positivity)
      _ ≤ _ := by
        rw [he k, he (k+1)]
        have e1 : Real.exp x * Real.exp x * Real.exp (x*(k:ℝ)) * Real.exp x =
            Real.exp (x*((k.succ:ℝ)+2)) := by
          simp only [← Real.exp_add, Nat.cast_succ]; congr 1 <;> ring
        have e2 : Real.exp (x*((k+1:ℕ):ℝ)) * Real.exp x ≤
            Real.exp (x*((k.succ:ℝ)+2)) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          push_cast
          nlinarith
        have lhs : ((k+1:ℕ):ℝ)*(Real.exp x*Real.exp x*‖u‖^2)*Real.exp (x*(k:ℝ))*Real.exp x+
            Real.exp (x*((k+1:ℕ):ℝ))*(Real.exp x*‖u‖) =
            ((k+1:ℕ):ℝ)*‖u‖^2*(Real.exp x * Real.exp x * Real.exp (x*(k:ℝ)) * Real.exp x) +
            ‖u‖*(Real.exp (x*((k+1:ℕ):ℝ)) * Real.exp x) := by ring
        rw [lhs,e1]
        simpa [add_mul] using add_le_add_left (mul_le_mul_of_nonneg_left e2 (norm_nonneg u))
          (((k+1:ℕ):ℝ)*‖u‖^2*Real.exp (x*((k.succ:ℝ)+2)))

end MZBlockBias

#print axioms MZBlockBias.rational_step_error

#print axioms MZBlockBias.power_step_error

#print axioms MZBlockBias.inverse_step_growth

#print axioms MZBlockBias.rational_weight_bias
