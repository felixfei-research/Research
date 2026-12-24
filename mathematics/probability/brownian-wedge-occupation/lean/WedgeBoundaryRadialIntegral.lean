import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic
open Real Set MeasureTheory intervalIntegral Filter
set_option maxHeartbeats 300000
noncomputable section
namespace BrownianWedgeOccupation

/-- Replace a fixed power of logarithm by arbitrarily small positive power.
This is used for actual integrability, not to assert a sharp time rate. -/
theorem log_power_majorant (x k δ : ℝ) (hx : 1≤x) (hk : 0<k) (hδ : 0<δ) :
    (Real.log x)^k ≤ (k/δ)^k*x^δ := by
  have hx0 : 0<x := lt_of_lt_of_le zero_lt_one hx
  have he : 0<δ/k := div_pos hδ hk
  have hh := Real.log_le_rpow_div hx0.le he
  calc
    _ ≤ (x^(δ/k)/(δ/k))^k :=
      Real.rpow_le_rpow (Real.log_nonneg hx) hh hk.le
    _ = _ := by
      rw [Real.div_rpow (by positivity) he.le,← Real.rpow_mul hx0.le]
      have e : δ/k*k=δ := by field_simp
      rw [e]
      have hInv : (k/δ)^k=1/(δ/k)^k := by
        have e2 : k/δ=1/(δ/k) := by field_simp
        rw [e2,Real.div_rpow (by norm_num : (0:ℝ)≤1) he.le,Real.one_rpow]
      rw [hInv]
      ring

def radialWeight (α r : ℝ) : ℝ := r^(α-1)*Real.sqrt (Real.log (2+r))/(1+r)

theorem radial_weight_nonnegative (α r : ℝ) (hr : 0≤r) :
    0≤radialWeight α r := by unfold radialWeight; positivity

theorem radial_weight_integrable (α R : ℝ) (hα : 0<α) (hR : 0≤R) :
    IntervalIntegrable (radialWeight α) volume 0 R := by
  have hc : ContinuousOn (fun r:ℝ => Real.sqrt (Real.log (2+r))/(1+r)) (uIcc 0 R) := by
    apply ContinuousOn.div
    · apply ContinuousOn.sqrt
      apply ContinuousOn.log (by fun_prop)
      intro x hx
      rw [uIcc_of_le hR] at hx
      have : 0≤x := hx.1
      linarith
    · fun_prop
    · intro x hx
      rw [uIcc_of_le hR] at hx
      have : 0≤x := hx.1
      linarith
  have hp : IntervalIntegrable (fun r : ℝ => r^(α-1)) volume 0 R :=
    intervalIntegrable_rpow' (show -1<α-1 by linarith)
  have hh := hp.mul_continuousOn hc
  have heq : radialWeight α = (fun r : ℝ => r^(α-1)*(Real.sqrt (Real.log (2+r))/(1+r))) := by
    funext r
    unfold radialWeight
    ring
  rw [heq]
  exact hh

theorem radial_weight_small (α r : ℝ) (hr0 : 0<r) (hr1 : r<1) :
    radialWeight α r ≤ Real.sqrt (Real.log 3)*r^(α-1) := by
  have hlog : Real.log (2+r)≤Real.log 3 :=
    Real.log_le_log (by linarith) (by linarith)
  have hs := Real.sqrt_le_sqrt hlog
  have hpow : 0≤r^(α-1) := Real.rpow_nonneg hr0.le _
  unfold radialWeight
  apply (div_le_iff₀ (by linarith : 0<1+r)).mpr
  calc
    _ ≤ r^(α-1)*Real.sqrt (Real.log 3) := mul_le_mul_of_nonneg_left hs hpow
    _ ≤ _ := by
      rw [mul_comm (r^(α-1))]
      exact le_mul_of_one_le_right (mul_nonneg (Real.sqrt_nonneg _) hpow) (by linarith)

def logWeightConstant (δ : ℝ) : ℝ := ((1/2:ℝ)/δ)^(1/2:ℝ)*3^δ

/-- A uniform majorant on the physical half-plane boundary-survival
radial weight. This controls all dimensions, including α=1. -/
theorem radial_weight_large (α r δ : ℝ) (hr : 1≤r) (hδ : 0<δ) :
    radialWeight α r ≤ logWeightConstant δ*r^(max (α-1) 0+δ-1) := by
  have hr0 : 0<r := lt_of_lt_of_le zero_lt_one hr
  have hc : 1≤2+r := by linarith
  have hlog := log_power_majorant (2+r) (1/2) δ hc (by norm_num) hδ
  rw [← Real.sqrt_eq_rpow] at hlog
  have h3 : (2+r)^δ ≤ 3^δ*r^δ := by
    rw [← Real.mul_rpow (by norm_num : (0:ℝ)≤3) hr0.le]
    exact Real.rpow_le_rpow (by linarith) (by linarith) hδ.le
  have hconst : 0≤((1/2:ℝ)/δ)^(1/2:ℝ) := by positivity
  have hb : Real.sqrt (Real.log (2+r))≤logWeightConstant δ*r^δ := by
    unfold logWeightConstant
    exact hlog.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h3 hconst)
  have hC : 0≤logWeightConstant δ := by unfold logWeightConstant; positivity
  have hpow : 0≤r^(α-1) := Real.rpow_nonneg hr0.le _
  unfold radialWeight
  calc
    _ ≤ r^(α-1)*(logWeightConstant δ*r^δ)/(1+r) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb hpow) (by linarith)
    _ ≤ r^(α-1)*(logWeightConstant δ*r^δ)/r :=
      div_le_div_of_nonneg_left (by positivity) hr0 (by linarith)
    _ = logWeightConstant δ*r^(α-2+δ) := by
      rw [show α-2+δ=(α-1)+δ-1 by ring]
      rw [Real.rpow_sub hr0 ((α-1)+δ) 1,Real.rpow_add hr0 (α-1) δ,Real.rpow_one]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hr (by linarith [le_max_left (α-1) 0])) hC

/-- Integrate the actual boundary radial weight up to R, with a small
power slack instead of sharper logarithmic orders. -/
theorem actual_radial_integral_bound (α R δ : ℝ) (hα : 0<α) (hR : 1≤R) (hδ : 0<δ) :
    (∫ r in (0:ℝ)..R, radialWeight α r) ≤
      (Real.sqrt (Real.log 3)/α+logWeightConstant δ/(max (α-1) 0+δ))*
        R^(max (α-1) 0+δ) := by
  let η := max (α-1) 0+δ
  have hη : 0<η := by unfold η; linarith [le_max_right (α-1) 0]
  have hi01 := radial_weight_integrable α 1 hα (by norm_num)
  have hi0R := radial_weight_integrable α R hα (by linarith)
  have hi1R := hi01.symm.trans hi0R
  have hsmall := intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num : (0:ℝ)≤1) hi01
    ((intervalIntegrable_rpow' (show -1<α-1 by linarith)).const_mul _)
    (fun r hr => radial_weight_small α r hr.1 hr.2)
  rw [intervalIntegral.integral_const_mul,integral_rpow (Or.inl (show -1<α-1 by linarith)),
    show α-1+1=α by ring,Real.one_rpow,Real.zero_rpow hα.ne',sub_zero] at hsmall
  have hlarge := intervalIntegral.integral_mono_on_of_le_Ioo hR hi1R
    ((intervalIntegrable_rpow' (show -1<η-1 by linarith)).const_mul _)
    (fun r hr => radial_weight_large α r δ hr.1.le hδ)
  rw [intervalIntegral.integral_const_mul,integral_rpow (Or.inl (show -1<η-1 by linarith)),
    show η-1+1=η by ring,Real.one_rpow] at hlarge
  rw [← intervalIntegral.integral_add_adjacent_intervals hi01 hi1R]
  have hp : 1≤R^η := Real.one_le_rpow hR hη.le
  have hC1 : 0≤Real.sqrt (Real.log 3)/α := by positivity
  have hC2 : 0≤logWeightConstant δ/η := by unfold logWeightConstant; positivity
  have hsmul := mul_le_mul_of_nonneg_left hp hC1
  change _ ≤ (Real.sqrt (Real.log 3)/α+logWeightConstant δ/η)*R^η
  nlinarith [hsmall,hlarge,hsmul,hC2,show
    Real.sqrt (Real.log 3)*(1/α)=Real.sqrt (Real.log 3)/α by ring,show
    logWeightConstant δ*((R^η-1)/η)=logWeightConstant δ/η*R^η-logWeightConstant δ/η by ring]

#print axioms log_power_majorant
#print axioms radial_weight_integrable
#print axioms radial_weight_small
#print axioms radial_weight_large
#print axioms actual_radial_integral_bound
end BrownianWedgeOccupation

