import EndoJordanSizes
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
noncomputable section
set_option maxHeartbeats 150000
namespace EndoJordan
open Filter
open scoped Topology BigOperators

theorem min_interpolates {a b ρ : ℝ} (ha : 0<a) (hb : 0<b) (h₀ : 0≤ρ) (h₁ : ρ≤1) :
    min a b ≤ a^(1-ρ)*b^ρ := by
  have h := sub_nonneg.mpr h₁
  rcases le_total a b with hab|hba
  · calc
      min a b = a^((1-ρ)+ρ) := by rw [min_eq_left hab,sub_add_cancel,Real.rpow_one]
      _ = a^(1-ρ)*a^ρ := Real.rpow_add ha ..
      _ ≤ a^(1-ρ)*b^ρ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow ha.le hab h₀) (Real.rpow_nonneg ha.le _)
  · calc
      min a b = b^((1-ρ)+ρ) := by rw [min_eq_right hba,sub_add_cancel,Real.rpow_one]
      _ = b^(1-ρ)*b^ρ := Real.rpow_add hb ..
      _ ≤ a^(1-ρ)*b^ρ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hb.le hba h) (Real.rpow_nonneg hb.le _)

theorem radius_le_one {D : ℝ} (hD : 0<D) (q n : ℕ) : radius D q n ≤ 1 := by
  unfold radius
  apply Real.rpow_le_one_of_one_le_of_nonpos
  · exact_mod_cast (Nat.succ_pos n).trans_le (EndoSpray.blockEdge_self_le _ _)
  · exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hD.le

theorem gap_exterior_coefficient_summable {D ρ : ℝ} (hD : 0<D) (hρ : ρ<1) (q : ℕ) :
    Summable (fun n : ℕ => (rows q n : ℝ)^2*radius D q n*(gap D q n)^(1-ρ)) := by
  let f := fun n : ℕ => (1:ℝ)/(n+1)^2
  have hf : Summable f := by
    have h := Real.summable_one_div_nat_pow.mpr (by norm_num : 1<(2:ℕ))
    simpa only [f,Nat.cast_succ] using (summable_nat_add_iff 1).2 h
  refine Summable.of_norm_bounded_eventually_nat (g := f) hf ?_
  have hpow : Tendsto (fun x : ℝ => x^((2*q+2:ℕ):ℝ) * Real.exp (-((1-ρ)*x))) atTop (𝓝 0) := by
    simpa only [neg_mul] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((2*q+2:ℕ):ℝ) (1-ρ) (sub_pos.mpr hρ))
  have hc : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [(tendsto_atTop.1 (tendsto_natCast_atTop_atTop (R:=ℝ))) b] with n hn
    linarith
  have h : ∀ᶠ n : ℕ in atTop,
      ((n:ℝ)+1)^((2*q+2:ℕ):ℝ) * Real.exp (-((1-ρ)*((n:ℝ)+1))) < 1 :=
    (hpow.comp hc).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))
  filter_upwards [h] with n hn
  have hn₁ : 0 < (n:ℝ)+1 := by positivity
  have hn₂ : (n:ℝ)+1 ≤ ((n:ℝ)+1)^2 := by nlinarith [sq_nonneg (n:ℝ)]
  have rB := radius_le_one hD q n
  have rP := radius_pos D q n
  have hs : 0≤1-ρ := (sub_pos.mpr hρ).le
  have hE : (gap D q n)^(1-ρ) ≤ Real.exp (-((1-ρ)*((n:ℝ)+1))) := by
    unfold gap
    rw [Real.mul_rpow rP.le (Real.exp_pos _).le,← Real.exp_mul]
    have hB := Real.rpow_le_one rP.le rB hs
    have hEa : -((↑(n+1):ℝ)^2)*(1-ρ) ≤ -((1-ρ)*((n:ℝ)+1)) := by
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right hn₂ hs]
    exact (mul_le_mul_of_nonneg_right hB (Real.exp_pos _).le).trans
      (by simpa only [one_mul] using Real.exp_le_exp.mpr hEa)
  have hGapPow := Real.rpow_nonneg (gap_pos D q n).le (1-ρ)
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) rP.le) hGapPow)]
  calc
    _ ≤ (rows q n:ℝ)^2 * Real.exp (-((1-ρ)*((n:ℝ)+1))) := by
      calc
        _ ≤ (rows q n:ℝ)^2 * 1 * (gap D q n)^(1-ρ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left rB (sq_nonneg _)) hGapPow
        _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hE (sq_nonneg _)
    _ ≤ f n := by
      apply (le_div_iff₀ (sq_pos_of_pos hn₁)).mpr
      have HH : ((rows q n:ℝ)^2 * Real.exp (-((1-ρ)*((n:ℝ)+1))))*((n:ℝ)+1)^2 =
        ((n:ℝ)+1)^(2*q+2:ℕ) * Real.exp (-((1-ρ)*((n:ℝ)+1))) := by
        simp only [rows,Nat.cast_pow,Nat.cast_succ,pow_add]
        rw [Nat.mul_comm 2 q,pow_mul]
        ring
      rw [HH]
      rw [Real.rpow_natCast] at hn
      exact hn.le

#print axioms gap_exterior_coefficient_summable
end EndoJordan
