import EndoExteriorRates
import EndoInterIncidence
noncomputable section
namespace EndoJordan
open Real Filter
open scoped Topology
theorem polynomial_exp_summable (q : ℕ) :
    Summable (fun n : ℕ => ((n:ℝ)+1)^q * Real.exp (-(n:ℝ))) := by
  let f := fun n : ℕ => 1/((n:ℝ)+1)^2
  have hf : Summable f := by
    have h := Real.summable_one_div_nat_pow.mpr (by norm_num : 1<(2:ℕ))
    simpa only [f,Nat.cast_succ] using (summable_nat_add_iff 1).2 h
  refine Summable.of_norm_bounded_eventually_nat (g:=f) hf ?_
  have H := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((q+2:ℕ):ℝ) 1 zero_lt_one
  have hc : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [(tendsto_atTop.1 (tendsto_natCast_atTop_atTop (R:=ℝ))) b] with n hn
    linarith
  have h : Tendsto (fun n : ℕ => ((n:ℝ)+1)^(q+2:ℕ)*Real.exp (-(n:ℝ))) atTop (𝓝 0) := by
    have ht := tendsto_const_nhds (x:=Real.exp 1) |>.mul (H.comp hc)
    rw [mul_zero] at ht
    apply ht.congr'
    filter_upwards [] with n
    change Real.exp 1 * (((n:ℝ)+1)^((q+2:ℕ):ℝ)*Real.exp (-(1:ℝ)*((n:ℝ)+1))) = _
    rw [Real.rpow_natCast,mul_left_comm,← Real.exp_add]
    congr 2
    ring
  filter_upwards [h.eventually (gt_mem_nhds (show (0:ℝ)<1 from zero_lt_one))] with n hn
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤((n:ℝ)+1)^q * Real.exp (-(n:ℝ)))]
  have hn' : 0<((n:ℝ)+1)^2 := by positivity
  change _ ≤ 1/((n:ℝ)+1)^2
  apply (le_div_iff₀ hn').mpr
  rw [mul_right_comm,← pow_add]
  exact hn.le

def tileGapBudget (D : ℝ) (q n : ℕ) : ℝ :=
  gap D q n + interGap D q n + interGap D q (n-1)

theorem tileGapBudget_nonneg (D : ℝ) (q n : ℕ) : 0≤tileGapBudget D q n :=
  add_nonneg (add_nonneg (gap_pos _ _ _).le (mul_pos (radius_pos _ _ _) (Real.exp_pos _)).le)
    (mul_pos (radius_pos _ _ _) (Real.exp_pos _)).le

theorem tileGapBudget_summable {D : ℝ} (hD : 0<D) (q : ℕ) :
    Summable (fun n : ℕ => (rows q n : ℝ)^2 * tileGapBudget D q n) := by
  have h := (polynomial_exp_summable (2*q)).mul_left (3:ℝ)
  apply h.of_nonneg_of_le
  · exact fun n => mul_nonneg (sq_nonneg _) (tileGapBudget_nonneg D q n)
  · intro n
    have HX (m : ℕ) (hm : n≤m+1) : Real.exp (-((m+1:ℕ):ℝ)^2) ≤ Real.exp (-(n:ℝ)) := by
      have H : (n:ℝ)≤(m:ℝ)+1 := by exact_mod_cast hm
      push_cast
      apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg (m:ℝ),Nat.cast_nonneg (α:=ℝ) m]
    have hGap : gap D q n ≤ Real.exp (-(n:ℝ)) := by
      unfold gap
      exact (mul_le_mul_of_nonneg_right (radius_le_one hD q n) (Real.exp_pos _).le).trans
        (by simp only [one_mul]; exact HX n (Nat.le_succ _))
    have hInter (m : ℕ) (hm : n≤m+1) : interGap D q m ≤ Real.exp (-(n:ℝ)) := by
      unfold interGap
      exact (mul_le_mul_of_nonneg_right (radius_le_one hD q (m+1)) (Real.exp_pos _).le).trans
        (by simp only [one_mul]; exact HX m hm)
    have H : tileGapBudget D q n ≤ 3*Real.exp (-(n:ℝ)) := by
      unfold tileGapBudget
      linarith [hGap,hInter n (by omega),hInter (n-1) (by omega)]
    calc
      _ ≤ (rows q n : ℝ)^2 * (3*Real.exp (-(n:ℝ))) := mul_le_mul_of_nonneg_left H (sq_nonneg _)
      _ = _ := by simp only [rows,Nat.cast_pow,Nat.cast_succ,← pow_mul,Nat.mul_comm q 2]; ring

#print axioms tileGapBudget_summable
end EndoJordan
