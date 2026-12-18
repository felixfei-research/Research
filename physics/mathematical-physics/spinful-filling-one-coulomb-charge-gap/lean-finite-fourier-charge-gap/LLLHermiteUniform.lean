import LLLMehlerKernel
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace LLLCharge
noncomputable section

theorem oscillator_diagonal_bound {r : ℝ} (hr : 0<r) (hr' : r<1) (n : ℕ) (x : ℝ) :
    r^n * (oscillator n x)^2 ≤
      ((1-r)⁻¹ / Real.sqrt (Real.pi/mehlerBeta r)) *
        Real.exp (-(mehlerBeta r)*x^2) := by
  have H := actual_normalized_mehler_kernel hr hr' x x
  have hb := mehler_beta_pos hr hr'
  have hr0 : (1-(r : ℂ)) ≠ 0 := by exact_mod_cast (sub_pos.mpr hr').ne'
  have hP : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hbc : (mehlerBeta r : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have Hnz : closedGaussianKernel r x x ≠ 0 := by
    unfold closedGaussianKernel
    exact mul_ne_zero (div_ne_zero (inv_ne_zero hr0)
      (Complex.cpow_ne_zero_iff.mpr (Or.inl (div_ne_zero hP hbc)))) (Complex.exp_ne_zero _)
  have hs : Summable fun j : ℕ => r^j*(oscillator j x)^2 := by
    apply Complex.summable_ofReal.mp
    push_cast [pow_two]
    simp_rw [← mul_assoc]
    by_contra hn
    rw [tsum_eq_zero_of_not_summable hn] at H
    exact Hnz H.symm
  have Hk : closedGaussianKernel r x x =
      ((((1-r)⁻¹ / Real.sqrt (Real.pi/mehlerBeta r)) *
        Real.exp (-(mehlerBeta r)*x^2) : ℝ) : ℂ) := by
    unfold closedGaussianKernel
    rw [show ((x+x)/2:ℝ)=x by ring,sub_self,Complex.ofReal_zero,zero_pow (by decide : 2≠0),
      mul_zero,sub_zero,← Complex.ofReal_div,complex_sqrt_cast (by positivity),
      ← Complex.ofReal_neg,← Complex.ofReal_pow,← Complex.ofReal_mul,← Complex.ofReal_exp,
      ← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_inv,← Complex.ofReal_div,
      ← Complex.ofReal_mul]
  have Heq : (∑' j : ℕ, r^j*(oscillator j x)^2) =
      ((1-r)⁻¹ / Real.sqrt (Real.pi/mehlerBeta r))*Real.exp (-(mehlerBeta r)*x^2) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_tsum]
    push_cast [pow_two]
    simpa [mul_assoc,Hk,pow_two] using H
  rw [← Heq]
  exact hs.le_tsum n (fun j _ => by positivity)

def diagProbe (n : ℕ) : ℝ := ((n:ℝ)+1)/((n:ℝ)+2)

theorem probe_range (n : ℕ) : 0<diagProbe n ∧ diagProbe n<1 := by
  unfold diagProbe
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩

theorem probe_pow_lower (n : ℕ) : Real.exp (-1) ≤ (diagProbe n)^n := by
  have h := (probe_range n).1
  rw [← Real.exp_log (pow_pos h _)]
  apply Real.exp_le_exp.mpr
  rw [Real.log_pow]
  have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [Real.log_inv] at hi
  have H : (diagProbe n)⁻¹ - 1 = 1/((n:ℝ)+1) := by
    unfold diagProbe
    field_simp
    ring
  rw [H] at hi
  have J := mul_le_mul_of_nonneg_left hi (show (0:ℝ)≤n by positivity)
  have E : (n:ℝ)*(1/((n:ℝ)+1)) ≤ 1 := by
    have hd : 0<(n:ℝ)+1 := by positivity
    rw [mul_one_div, div_le_one hd]
    linarith
  nlinarith

theorem oscillator_polynomial_gaussian_envelope (n : ℕ) (x : ℝ) :
    (oscillator n x)^2 ≤
      (Real.exp 1/Real.sqrt Real.pi) * ((n:ℝ)+2) *
        Real.exp (-x^2/(2*(n:ℝ)+3)) := by
  obtain ⟨hr,hr'⟩ := probe_range n
  have H := oscillator_diagonal_bound hr hr' n x
  have H' := mul_le_mul_of_nonneg_right (probe_pow_lower n) (sq_nonneg (oscillator n x))
  have J := H'.trans H
  have E1 : (1-diagProbe n)⁻¹ = (n:ℝ)+2 := by
    unfold diagProbe
    field_simp
    ring
  have E2 : mehlerBeta (diagProbe n) = 1/(2*(n:ℝ)+3) := by
    unfold mehlerBeta diagProbe
    field_simp
    ring
  rw [E1,E2] at J
  have hden : Real.sqrt Real.pi ≤ Real.sqrt (Real.pi/(1/(2*(n:ℝ)+3))) := by
    apply Real.sqrt_le_sqrt
    rw [div_div_eq_mul_div,div_one]
    have hn : (0:ℝ)≤n := Nat.cast_nonneg _
    have he : 0≤(2*(n:ℝ)+3)-1 := by linarith
    have H := mul_nonneg Real.pi_pos.le he
    nlinarith
  have G := div_le_div_of_nonneg_left (show 0≤(n:ℝ)+2 by positivity)
    (Real.sqrt_pos.mpr Real.pi_pos) hden
  have G' := mul_le_mul_of_nonneg_right G
    (Real.exp_pos (-(1/(2*(n:ℝ)+3))*x^2)).le
  have I := mul_le_mul_of_nonneg_left (J.trans G') (Real.exp_pos 1).le
  rw [← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul] at I
  convert I using 1 <;> ring

#print axioms oscillator_polynomial_gaussian_envelope
end
end LLLCharge
