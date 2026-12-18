import LLLGramSimplify

namespace LLLCharge
noncomputable section

theorem exp_neg_le_factorial_div_pow (k : ℕ) {z : ℝ} (hz : 0<z) :
    Real.exp (-z) ≤ (k.factorial : ℝ)/z^k := by
  have H : z^k/(k.factorial : ℝ) ≤ Real.exp z := by
    rw [Real.exp_eq_exp_ℝ, congrFun (NormedSpace.exp_eq_tsum_div (𝕂 := ℝ) (𝔸 := ℝ)) z] 
    exact (NormedSpace.expSeries_div_summable ℝ z).le_tsum k
      (fun j _ => by positivity)
  have H' := mul_le_mul_of_nonneg_right
    ((div_le_iff₀ (by positivity : 0<(k.factorial:ℝ))).mp H)
    (Real.exp_pos (-z)).le
  have E : Real.exp z*(k.factorial:ℝ)*Real.exp (-z) = (k.factorial:ℝ) := by
    rw [mul_comm (Real.exp z),mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
  rw [E] at H'
  exact (le_div_iff₀ (pow_pos hz _)).mpr (by nlinarith)

theorem pow_small_from_pow32 {b M : ℝ} (hb : 1≤b) (h : b^32≤M) {k : ℕ} (hk : k≤32) :
    b^k≤M :=
  (pow_le_pow_right₀ hb hk).trans h

theorem exp_window_inverse_bound {M B L : ℝ}
    (hM : 0<M) (hB : 0<B) (hL : M≤L^2) :
    Real.exp (-L^2/(36*B)) ≤ (Nat.factorial 12 : ℝ)*36^12*B^12/M^12 := by
  have hp : 0 < M/(36*B) := by positivity
  have H : Real.exp (-L^2/(36*B)) ≤ Real.exp (- (M/(36*B))) := by
    apply Real.exp_le_exp.mpr
    have E := div_le_div_of_nonneg_right hL (show 0≤36*B by positivity)
    rw [neg_div]
    linarith
  refine H.trans ((exp_neg_le_factorial_div_pow 12 hp).trans_eq ?_)
  rw [div_pow,mul_pow]
  field_simp

/-- The order-16 Poisson-frequency term is already O(M^-7) under
the stronger-than-log admissible window B^32 ≤ M. -/
theorem frequency_error_power {M a : ℝ} {N : ℕ}
    (hM : 0<M) (ha : 0<a) (hMa : M*a^2=2*Real.pi)
    (hN : ((N:ℝ)+2)^32≤M) :
    pairIntegralBound 16 N/(2*Real.pi)^16*a^16*frequencyConstant 16 ≤
      ((4:ℝ)^16 * (Real.exp 1/Real.sqrt Real.pi) * Real.sqrt (2*Real.pi) *
       frequencyConstant 16 / (2*Real.pi)^8) / M^7 := by
  have zn : (0:ℝ)≤N := Nat.cast_nonneg _
  have hB : 1≤(N:ℝ)+2 := by linarith
  have hc : 0≤frequencyConstant 16 := tsum_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have H := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (pairIntegralBound_poly 16 N)
      (show 0≤(2*Real.pi)^16 by positivity))
    (show 0≤a^16*frequencyConstant 16 by positivity)
  rw [← mul_assoc,← mul_assoc] at H
  have hA : a^16=(2*Real.pi/M)^8 := by
    rw [show (16:ℕ)=2*8 by decide,pow_mul]
    congr 1
    exact (eq_div_iff hM.ne').mpr (by linarith only [hMa])
  rw [hA] at H ⊢
  have hpoly := pow_small_from_pow32 hB hN (show (18:ℕ)≤32 by decide)
  apply H.trans
  calc
    _ = ((4:ℝ)^16 * (Real.exp 1/Real.sqrt Real.pi) * Real.sqrt (2*Real.pi) *
       frequencyConstant 16/(2*Real.pi)^8) * ((N:ℝ)+2)^18 / M^8 := by
      rw [div_pow]
      have hn := Real.pi_pos.ne'
      field_simp
    _ ≤ _ := by
      rw [show M^8=M^7*M by rw [pow_succ]]
      have hC : 0 ≤ (4:ℝ)^16 * (Real.exp 1/Real.sqrt Real.pi) * Real.sqrt (2*Real.pi) *
          frequencyConstant 16/(2*Real.pi)^8 := by positivity
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith [mul_le_mul_of_nonneg_left hpoly (mul_nonneg hC (by positivity : 0≤M^7))]

#print axioms exp_window_inverse_bound
#print axioms frequency_error_power
end
end LLLCharge
