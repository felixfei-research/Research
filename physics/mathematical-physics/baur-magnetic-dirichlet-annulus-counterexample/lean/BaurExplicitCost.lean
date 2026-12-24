import BaurExplicitMass

open MeasureTheory Set Real Filter
noncomputable section
namespace BaurAnnulus

def p (m : ℕ) (x : ℝ) : ℝ := x^(m+1)*Real.exp (-x)
def holeCost0 : ℝ := ∫ x in Icc a 1, p 0 x*(h x)^2*(1/(x*L))^2
def holeCostTail (m : ℕ) : ℝ := ∫ x in Icc a b, p m x*(h x)^2*(a/x^2)^2

theorem inv_integrable {c d : ℝ} (hc : 0<c) :
    IntegrableOn (fun x : ℝ => x⁻¹) (Icc c d) := by
  apply ContinuousOn.integrableOn_Icc
  exact continuousOn_id.inv₀ (fun x hx => (hc.trans_le hx.1).ne')

theorem physical_inv_integral {c d : ℝ} (hc : 0<c) (hcd : c≤d) :
    (∫ x in Icc c d, x⁻¹)=Real.log (d/c) := by
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hcd]
  apply integral_inv
  rw [uIcc_of_le hcd]
  exact fun hm => (not_le_of_gt hc) hm.1

theorem invsq_integrable {c d : ℝ} (hc : 0<c) :
    IntegrableOn (fun x : ℝ => (x⁻¹)^2) (Icc c d) := by
  apply ContinuousOn.integrableOn_Icc
  exact (continuousOn_id.inv₀ (fun x hx => (hc.trans_le hx.1).ne')).pow 2

theorem physical_invsq_integral {c d : ℝ} (hc : 0<c) (hcd : c≤d) :
    (∫ x in Icc c d, (x⁻¹)^2)=c⁻¹-d⁻¹ := by
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hcd]
  have hz : 0 ∉ uIcc c d := by
    rw [uIcc_of_le hcd]
    exact fun hm => (not_le_of_gt hc) hm.1
  have hEq : (fun x : ℝ => (x⁻¹)^2) = fun x : ℝ => x^(-2:ℤ) := by
    funext x
    simp [zpow_neg,inv_pow] <;> rfl
  rw [hEq,integral_zpow (Or.inr ⟨by decide,hz⟩)]
  norm_num [zpow_neg] <;> ring

theorem exp_le_one {x : ℝ} (hx : x∈Icc a b) : Real.exp (-x)≤1 := by
  have hx0 : 0≤x := a_pos.le.trans hx.1
  simpa using (Real.exp_le_exp.mpr (show -x≤0 by linarith))

theorem hsq_le_one {x : ℝ} (hx : x∈Icc a b) : (h x)^2≤1 := by
  simpa using pow_le_pow_left₀ (h_nonneg hx) (h_le_one hx) 2

theorem p_factor_le {x : ℝ} (m : ℕ) (hx : x∈Icc a b) :
    p m x*(h x)^2≤x^(m+1) := by
  have hx0 : 0≤x := a_pos.le.trans hx.1
  unfold p
  calc
    _ ≤ x^(m+1)*1*1 := by gcongr; exact exp_le_one hx; exact hsq_le_one hx
    _ = _ := by ring

theorem cost0_bound (hi : IntegrableOn (fun x => p 0 x*(h x)^2*(1/(x*L))^2) (Icc a 1)) :
    holeCost0≤1/64 := by
  have hab : a≤1 := a_lt_one.le
  have hb : 1≤b := by linarith [b_bounds.1]
  have hdom : IntegrableOn (fun x : ℝ => (1/L^2)*x⁻¹) (Icc a 1) :=
    (inv_integrable a_pos).const_mul _
  have hh : holeCost0≤∫ x in Icc a 1,(1/L^2)*x⁻¹ := by
    unfold holeCost0
    apply setIntegral_mono_on hi hdom measurableSet_Icc
    intro x hx
    have hx0 : 0<x := a_pos.trans_le hx.1
    have habx : x∈Icc a b := ⟨hx.1,hx.2.trans hb⟩
    have hp := p_factor_le 0 habx
    simp only [Nat.zero_add,pow_one] at hp
    calc
      _ ≤ x*(1/(x*L))^2 := mul_le_mul_of_nonneg_right hp (sq_nonneg _)
      _ = _ := by field_simp [hx0.ne',L_pos.ne'] <;> ring
  rw [integral_const_mul,physical_inv_integral a_pos hab,←show L=Real.log (1/a) from rfl] at hh
  have he : (1/L^2)*L=1/L := by field_simp [L_pos.ne']
  rw [he] at hh
  exact hh.trans (one_div_le_one_div_of_le (by norm_num) L_ge64)

theorem cost1_bound (hi : IntegrableOn (fun x => p 1 x*(h x)^2*(a/x^2)^2) (Icc a b)) :
    holeCostTail 1≤a := by
  have hab : a≤b := by unfold b; linarith
  have hdom : IntegrableOn (fun x : ℝ => a^2*(x⁻¹)^2) (Icc a b) :=
    (invsq_integrable a_pos).const_mul _
  have hh : holeCostTail 1≤∫ x in Icc a b,a^2*(x⁻¹)^2 := by
    unfold holeCostTail
    apply setIntegral_mono_on hi hdom measurableSet_Icc
    intro x hx
    have hx0 : 0<x := a_pos.trans_le hx.1
    have hp := p_factor_le 1 hx
    calc
      _ ≤ x^2*(a/x^2)^2 := mul_le_mul_of_nonneg_right hp (sq_nonneg _)
      _ = _ := by field_simp [hx0.ne'] <;> ring
  rw [integral_const_mul,physical_invsq_integral a_pos hab] at hh
  have hb0 : 0<b := by linarith [b_bounds.1]
  have hle : a⁻¹-b⁻¹≤a⁻¹ := sub_le_self _ (inv_nonneg.mpr hb0.le)
  calc
    _ ≤ a^2*(a⁻¹-b⁻¹) := hh
    _ ≤ a^2*a⁻¹ := mul_le_mul_of_nonneg_left hle (sq_nonneg a)
    _ = a := by field_simp [a_pos.ne']

theorem log_b_div_a_le130 : Real.log (b/a)≤130 := by
  have hb0 : 0<b := by linarith [b_bounds.1]
  have hl := Real.log_le_log (div_pos hb0 a_pos)
    (div_le_div_of_nonneg_right b_bounds.2.le a_pos.le)
  have hl2 : Real.log 2≤1 := by
    have ht := Real.log_le_sub_one_of_pos (show 0<(2:ℝ) by norm_num)
    norm_num at ht
    exact ht
  have h4 : Real.log 4=2*Real.log 2 := by
    rw [show (4:ℝ)=(2:ℝ)^2 by norm_num,Real.log_pow]
    norm_num
  have ha : Real.log a=-(128*Real.log 2) := by unfold a; rw [Real.log_inv,Real.log_pow]; norm_num
  rw [Real.log_div (by norm_num : (4:ℝ)≠0) a_pos.ne',h4,ha] at hl
  linarith

theorem cost2_bound (hi : IntegrableOn (fun x => p 2 x*(h x)^2*(a/x^2)^2) (Icc a b)) :
    holeCostTail 2≤130*a^2 := by
  have hab : a≤b := by unfold b; linarith
  have hdom : IntegrableOn (fun x : ℝ => a^2*x⁻¹) (Icc a b) :=
    (inv_integrable a_pos).const_mul _
  have hh : holeCostTail 2≤∫ x in Icc a b,a^2*x⁻¹ := by
    unfold holeCostTail
    apply setIntegral_mono_on hi hdom measurableSet_Icc
    intro x hx
    have hx0 : 0<x := a_pos.trans_le hx.1
    have hp := p_factor_le 2 hx
    calc
      _ ≤ x^3*(a/x^2)^2 := mul_le_mul_of_nonneg_right hp (sq_nonneg _)
      _ = _ := by field_simp [hx0.ne'] <;> ring
  rw [integral_const_mul,physical_inv_integral a_pos hab] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_left log_b_div_a_le130 (sq_nonneg a)).trans_eq (by ring))

/-- Actual Eq. witness numerator after the radial ground-state/IBP
identity of the paper. All three integrals are the explicit cutoffs,
not postulated numerical bounds. -/
theorem actual_three_trial_negative
    (hm0 : IntegrableOn (fun x => w 0 x*h x*(eta0 x)^2) (Icc a b))
    (hm1 : IntegrableOn (fun x => w 1 x*h x*(etaTail x)^2) (Icc a b))
    (hm2 : IntegrableOn (fun x => w 2 x*h x*(etaTail x)^2) (Icc a b))
    (hc0 : IntegrableOn (fun x => p 0 x*(h x)^2*(1/(x*L))^2) (Icc a 1))
    (hc1 : IntegrableOn (fun x => p 1 x*(h x)^2*(a/x^2)^2) (Icc a b))
    (hc2 : IntegrableOn (fun x => p 2 x*(h x)^2*(a/x^2)^2) (Icc a b)) :
    -(b-1)/b*mass 0 eta0+holeCost0<0 ∧
    -(b-2)/b*mass 1 etaTail+holeCostTail 1<0 ∧
    -(b-3)/b*mass 2 etaTail+holeCostTail 2<0 := by
  have hb0 : 0<b := by linarith [b_bounds.1]
  have d0 : (1:ℝ)/2≤(b-1)/b := (le_div_iff₀ hb0).mpr (by linarith [b_bounds.1])
  have d1 : (1:ℝ)/4≤(b-2)/b := (le_div_iff₀ hb0).mpr (by linarith [b_bounds.1])
  have d2 : a/4≤(b-3)/b := by
    apply (le_div_iff₀ hb0).mpr
    have he : b-3=a := by unfold b <;> ring
    rw [he]
    nlinarith only [mul_nonneg a_pos.le (sub_nonneg.mpr b_bounds.2.le)]
  have e0 := mul_le_mul d0 (exact_mass0_lower hm0) (by norm_num) (by linarith only [d0])
  have e1 := mul_le_mul d1 (exact_mass_tail_lower 1 hm1) (by norm_num) (by linarith only [d1])
  have e2 := mul_le_mul d2 (exact_mass_tail_lower 2 hm2) (by norm_num) ((div_nonneg a_pos.le (by norm_num : (0:ℝ)≤4)).trans d2)
  have small1 : a<1/432 := by unfold a; norm_num
  have small2 : 130*a<1/432 := by unfold a; norm_num
  have small2' := mul_lt_mul_of_pos_right small2 a_pos
  refine ⟨?_,?_,?_⟩
  · rw [neg_div]; linarith only [e0,cost0_bound hc0]
  · rw [neg_div]; linarith only [e1,cost1_bound hc1,small1]
  · rw [neg_div]; nlinarith only [e2,cost2_bound hc2,small2']

#print axioms physical_inv_integral
#print axioms physical_invsq_integral
#print axioms cost0_bound
#print axioms cost1_bound
#print axioms cost2_bound
#print axioms actual_three_trial_negative
end BaurAnnulus
