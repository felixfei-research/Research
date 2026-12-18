import XYBootstrap
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
open Set Finset
noncomputable section
namespace MarginalXY

lemma power_increment_lower (a : ℝ) (ha0 : 0 < a) (ha1 : a ≤ 1) (i : ℕ) :
    a*((i:ℝ)+1)^(a-1) ≤ ((i:ℝ)+1)^a-(i:ℝ)^a := by
  by_cases hi : i=0
  · subst i
    simpa [Real.zero_rpow ha0.ne'] using ha1
  have hi0 : 0 < (i:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hi
  have hab : (i:ℝ) < (i:ℝ)+1 := by linarith
  have hd (t : ℝ) (ht : t ∈ Icc (i:ℝ) ((i:ℝ)+1)) :
      HasDerivAt (fun x : ℝ => x^a) (a*t^(a-1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl (hi0.trans_le ht.1).ne')
  obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope (fun x : ℝ => x^a) hab
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
  have hv := (hd t (Ioo_subset_Icc_self ht)).deriv
  rw [hv, show (i:ℝ)+1-i=1 by ring,div_one] at he
  rw [← he]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (hi0.trans ht.1)
    ht.2.le (sub_nonpos.mpr ha1)) ha0.le

lemma power_sum_upper (a : ℝ) (ha0 : 0 < a) (ha1 : a ≤ 1) (m : ℕ) :
    a*(∑ i ∈ range m, ((i:ℝ)+1)^(a-1)) ≤ (m:ℝ)^a := by
  induction m with
  | zero => simp [Real.zero_rpow ha0.ne']
  | succ m ih =>
    rw [sum_range_succ,mul_add,Nat.cast_succ]
    linarith [power_increment_lower a ha0 ha1 m]

lemma profileCost_power (b : ℝ) (hb0 : 0 < b) (hb1 : b ≤ 1/2)
    (F : ℕ → ℝ) (hF : ∀ i, F i ≤ ((i:ℝ)+1)^(-b)) (i : ℕ) :
    profileCost F i ≤ (1+3/(1-b))*((i:ℝ)+1)^(1-b) := by
  have hpos : 0 < 1-b := by linarith
  have hle : 1-b ≤ 1 := by linarith
  have h1 := power_sum_upper (1-b) hpos hle (i+3)
  have h2 := mul_le_mul_of_nonneg_left (sum_le_sum (s:=range (i+3)) fun j _ => hF j) hpos.le
  rw [show 1-b-1 = -b by ring,Nat.cast_add,Nat.cast_ofNat] at h1
  have h3 : (∑ j ∈ range (i+3), F j) ≤ ((i:ℝ)+3)^(1-b)/(1-b) := by
    apply (le_div_iff₀ hpos).2
    linarith
  have h4 : ((i:ℝ)+3)^(1-b) ≤ 3*((i:ℝ)+1)^(1-b) := by
    have hpow := Real.rpow_le_rpow (by positivity : 0 ≤ (i:ℝ)+3)
      (show (i:ℝ)+3 ≤ 3*((i:ℝ)+1) by have h : (0:ℝ) ≤ i := Nat.cast_nonneg i; linarith) hpos.le
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) (by positivity)] at hpow
    exact hpow.trans (mul_le_mul_of_nonneg_right (by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3) hle) (by positivity))
  have h5 : 1 ≤ ((i:ℝ)+1)^(1-b) := Real.one_le_rpow (by have h : (0:ℝ) ≤ i := Nat.cast_nonneg i; linarith) hpos.le
  have hh := div_le_div_of_nonneg_right h4 hpos.le
  unfold profileCost
  calc
    _ ≤ 1+(3*((i:ℝ)+1)^(1-b))/(1-b) := add_le_add_left (h3.trans hh) _
    _ ≤ ((i:ℝ)+1)^(1-b)+(3*((i:ℝ)+1)^(1-b))/(1-b) := add_le_add_right h5 _
    _ = _ := by ring

#print axioms profileCost_power

theorem power_second_stage (A ε b : ℝ) (hA : 0 ≤ A) (he : 0 ≤ ε)
    (hb0 : 0 < b) (hb1 : b ≤ 1/2) (hsmall : 2*A*ε*(1+3/(1-b)) ≤ 1)
    (F : ℕ → ℝ) (hF : ∀ i, F i ≤ ((i:ℝ)+1)^(-b)) (m : ℕ) (hm : 0 < m) :
    rotationMajor A ε F (fun _ => (m:ℝ)^(b-1)) m ≤ Real.exp (-(ε/2)*(m:ℝ)^b) := by
  let h : ℝ := (m:ℝ)^(b-1)
  let C : ℝ := 1+3/(1-b)
  have hmp : 0 < (m:ℝ) := by exact_mod_cast hm
  have hpos : 0 < 1-b := by linarith
  have hC : 0 ≤ C := by unfold C; positivity
  have hh : h*(m:ℝ)^(1-b) = 1 := by
    unfold h
    rw [← Real.rpow_add hmp,show b-1+(1-b)=0 by ring,Real.rpow_zero]
  have hh' : (m:ℝ)*h = (m:ℝ)^b := by
    unfold h
    calc
      _ = (m:ℝ)^(1:ℝ)*(m:ℝ)^(b-1) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hmp,show 1+(b-1)=b by ring]
  have hbound (i : ℕ) (hi : i ∈ range m) : h^2*profileCost F i ≤ C*h := by
    have hi' : (i:ℝ)+1 ≤ m := by exact_mod_cast (Nat.succ_le_of_lt (mem_range.mp hi))
    have hweak := Real.rpow_le_rpow (by positivity : 0 ≤ (i:ℝ)+1) hi' (by linarith : 0 ≤ 1-b)
    calc
      _ ≤ h^2*(C*((i:ℝ)+1)^(1-b)) := mul_le_mul_of_nonneg_left (profileCost_power b hb0 hb1 F hF i) (sq_nonneg _)
      _ ≤ h^2*(C*(m:ℝ)^(1-b)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hweak hC) (sq_nonneg _)
      _ = C*h := by
        calc
          _ = C*h*(h*(m:ℝ)^(1-b)) := by ring
          _ = _ := by rw [hh,mul_one]
  have hcost : (∑ i ∈ range m, h^2*profileCost F i) ≤ C*((m:ℝ)*h) := by
    calc
      _ ≤ ∑ _i ∈ range m, C*h := sum_le_sum hbound
      _ = _ := by simp [mul_left_comm]
  have hgain : (∑ _i ∈ range m, h) = (m:ℝ)^b := by simpa using hh'
  rw [hh'] at hcost
  change Real.exp (-ε*(∑ _i ∈ range m, h)+A*ε^2*(∑ i ∈ range m, h^2*profileCost F i)) ≤ _
  rw [hgain]
  apply Real.exp_le_exp.mpr
  have hc := mul_le_mul_of_nonneg_left hcost (by positivity : 0 ≤ A*ε^2)
  have hs : A*ε^2*C ≤ ε/2 := by
    have h := mul_le_mul_of_nonneg_right hsmall he
    change 2*A*ε*C*ε ≤ 1*ε at h
    nlinarith
  have hf := mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg hmp.le b)
  linarith

#print axioms power_second_stage
end MarginalXY
