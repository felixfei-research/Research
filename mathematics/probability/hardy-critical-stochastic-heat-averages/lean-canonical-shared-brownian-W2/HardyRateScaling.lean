import HardyKernelRadial
namespace HardyShortTime
noncomputable def varianceRate (d : ℕ) (R : ℝ) : ℝ :=
  if d=3 then R⁻¹ else if d=4 then Real.log R/R^2 else 1/R^2

theorem varianceRate_nonneg (d : ℕ) {R : ℝ} (hR : 2 ≤ R) :
    0 ≤ varianceRate d R := by
  have h : 0 ≤ R := by linarith
  have hl : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
  unfold varianceRate
  split_ifs <;> positivity

theorem normalized_radial_rate (d : ℕ) {R A K : ℝ} (hd : 3 ≤ d)
    (hR : 2 ≤ R) (hA : 0 ≤ A) (hK : 0 ≤ K) :
    R^(2-(d:ℝ))*(A+K*radialRate d R) ≤
      (2*A+2*K+K*2^((d:ℝ)-4))*varianceRate d R := by
  have hr : 0 < R := by linarith
  by_cases h3 : d=3
  · subst d
    have he : (2:ℝ)-3 = -1 := by norm_num
    simp only [Nat.cast_ofNat, he, Real.rpow_neg_one, radialRate, varianceRate, if_true,mul_one]
    have hhead : A+K ≤ 2*A+2*K+K*2^((3:ℝ)-4) := by
      nlinarith [mul_nonneg hK (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) ((3:ℝ)-4))]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right hhead (inv_nonneg.mpr hr.le)
  by_cases h4 : d=4
  · subst d
    have hl : (1:ℝ)/2 ≤ Real.log R := by
      have h2 := Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num)
      have hR' := Real.log_le_log (by norm_num : (0:ℝ)<2) hR
      linarith
    have hlog : 0 ≤ Real.log R := by linarith
    have he : (2:ℝ)-4 = -((2:ℕ):ℝ) := by norm_num
    simp only [Nat.cast_ofNat, he, Real.rpow_neg hr.le, Real.rpow_natCast, radialRate,
      varianceRate,h3,if_false,if_true]
    have head : A + K * (2 * Real.log R) ≤
        (2*A+2*K+K*2^((4:ℝ)-4))*Real.log R := by
      nlinarith [mul_nonneg hA (sub_nonneg.mpr hl),
        mul_nonneg (mul_nonneg hK (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) ((4:ℝ)-4))) hlog]
    let Z : ℝ := 2*A+2*K+K*(2:ℝ)^((4:ℝ)-4)
    change (R^((2:ℕ):ℝ))⁻¹*(A+K*(2*Real.log R)) ≤ Z*(Real.log R/R^2)
    rw [Real.rpow_natCast]
    calc
      _ = (A+K*(2*Real.log R))/R^2 := by rw [div_eq_mul_inv]; ac_rfl
      _ ≤ (Z*Real.log R)/R^2 := div_le_div_of_nonneg_right head (sq_nonneg R)
      _ = _ := by ring
  have hdn : 5 ≤ d := by omega
  have hdn' : (5:ℝ) ≤ d := by exact_mod_cast hdn
  simp only [radialRate,varianceRate,h3,h4,if_false]
  rw [Real.mul_rpow (by norm_num) hr.le, mul_add]
  have hpow : R^(2-(d:ℝ))*R^((d:ℝ)-4) = 1/R^2 := by
    rw [← Real.rpow_add hr, show 2-(d:ℝ)+((d:ℝ)-4) = -((2:ℕ):ℝ) by ring,
      Real.rpow_neg hr.le,Real.rpow_natCast,one_div]
  have hbase : R^(2-(d:ℝ)) ≤ 1/R^2 := by
    have hh := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ R by linarith)
      (show 2-(d:ℝ) ≤ -((2:ℕ):ℝ) by norm_num; linarith)
    simpa [Real.rpow_neg hr.le,Real.rpow_natCast,one_div] using hh
  calc
    _ = A*R^(2-(d:ℝ)) + (K*2^((d:ℝ)-4))*(1/R^2) := by
      rw [← hpow]; ring
    _ ≤ A*(1/R^2)+(K*2^((d:ℝ)-4))*(1/R^2) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hbase hA) _
    _ ≤ _ := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
end HardyShortTime
