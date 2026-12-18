import XYRotationCost
open Set MeasureTheory Complex
open scoped Real
noncomputable section
namespace MarginalXY

def character1 (k : ℤ) (θ : ℝ) : ℂ := Complex.exp ((k:ℂ)*(θ:ℂ)*I)

lemma character1_integral (k : ℤ) :
    (∫ θ, character1 k θ ∂angleMeasure) = if k = 0 then ((2*Real.pi:ℝ):ℂ) else 0 := by
  unfold angleMeasure
  rw [← intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2*Real.pi)]
  by_cases hk : k = 0
  · subst k
    simp [character1, intervalIntegral.integral_const]
  · rw [if_neg hk]
    let c : ℂ := (k:ℂ)*I
    have hc : c ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
    let F := fun t : ℝ => Complex.exp ((t:ℂ)*c)/c
    have hd (t : ℝ) : HasDerivAt F (character1 k t) t := by
      have h := (((Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt).mul_const c).cexp.div_const c
      convert h using 1
      unfold character1 c
      rw [show (k:ℂ)*(t:ℂ)*I = (t:ℂ)*((k:ℂ)*I) by ring]
      change Complex.exp ((t:ℂ)*c) = Complex.exp ((t:ℂ)*c)*(1*c)/c
      rw [one_mul, mul_div_cancel_right₀ _ hc]
    have hi : IntervalIntegrable (character1 k) volume 0 (2*Real.pi) := by
      apply Continuous.intervalIntegrable
      unfold character1
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hi]
    unfold F c
    rw [show (((2*Real.pi:ℝ):ℂ))*((k:ℂ)*I) = (k:ℂ)*(2*Real.pi*I) by push_cast; ring,
        Complex.exp_int_mul,Complex.exp_two_pi_mul_I]
    simp

def character {n : ℕ} (k : Fin n → ℤ) (θ : Fin n → ℝ) :=
  ∏ i, character1 (k i) (θ i)

lemma character_mul {n : ℕ} (k l : Fin n → ℤ) (θ : Fin n → ℝ) :
    character k θ * character l θ = character (k+l) θ := by
  unfold character
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold character1
  rw [← Complex.exp_add]
  congr 1
  simp only [Pi.add_apply,Int.cast_add]
  ring

theorem character_integral_re_nonnegative {n : ℕ} (k : Fin n → ℤ) :
    0 ≤ (∫ θ, character k θ ∂angleProduct n).re := by
  unfold character angleProduct
  rw [integral_fin_nat_prod_eq_prod]
  simp_rw [character1_integral]
  have he (i : Fin n) : (if k i = 0 then ((2*Real.pi:ℝ):ℂ) else 0) =
      ((if k i = 0 then 2*Real.pi else 0 : ℝ):ℂ) := by split <;> simp_all
  simp_rw [he, ← Complex.ofReal_prod, Complex.ofReal_re]
  exact Finset.prod_nonneg fun i _ => by split <;> positivity

#print axioms character_integral_re_nonnegative
end MarginalXY
