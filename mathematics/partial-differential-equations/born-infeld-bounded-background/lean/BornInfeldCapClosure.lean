import BornInfeldAxialCap
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory Set Real intervalIntegral
noncomputable section
namespace BornInfeldAtomicCaps

/-- Recover the log derivative of the cap axis coefficient directly from the
actual differentiated quadratic matching relation κ=R^n L(R,0)/2. -/
theorem cap_matched_log_derivative {L : ℝ → ℝ} {R Lr a : ℝ}
    (n : ℕ) (hn : 0 < n) (hR : 0 < R) (hL : 0 < L R)
    (hD : HasDerivAt L Lr R)
    (hMatch : HasDerivAt (fun s => s^n*L s/2)
      (-2*(n:ℝ)*a*(R^n*L R/2)) R) :
    (n:ℝ)/R+Lr/L R = -2*(n:ℝ)*a := by
  have hp : HasDerivAt (fun s : ℝ => s^n) ((n:ℝ)*R^(n-1)) R := by
    simpa using (hasDerivAt_id R).fun_pow n
  have hd := (hp.fun_mul hD).div_const 2
  have he := hd.unique hMatch
  have hpow : R^n=R^(n-1)*R := by
    nth_rw 1 [← Nat.sub_add_cancel (show 1 ≤ n by omega), pow_succ]
  rw [hpow] at he
  field_simp
  apply (mul_left_cancel₀ (pow_ne_zero (n-1) hR.ne'))
  linear_combination 2*he

/-- The axis limit in Eq. (cap-div) vanishes as a theorem of the actual
matched derivative, rather than as an assumed cancellation. -/
theorem cap_matched_axis_divergence (m : ℕ) (hm : 3 ≤ m)
    {L : ℝ → ℝ} {R Lr a K : ℝ} (hR : 0 < R) (hL : 0 < L R)
    (hD : HasDerivAt L Lr R)
    (hK : 2*a+1/R=R^(2*(m-2)+1)*K)
    (hMatch : HasDerivAt (fun s => s^(2*(m-2))*L s/2)
      (-2*(↑(2*(m-2)):ℝ)*a*(R^(2*(m-2))*L R/2)) R) :
    Lr/(2*R^(m-1)*(Real.sqrt (L R))^3) +
      R^(m-2)*K*(↑(m-2):ℝ)/Real.sqrt (L R) = 0 := by
  have hn : 0 < 2*(m-2) := by omega
  have hlog := cap_matched_log_derivative (2*(m-2)) hn hR hL hD hMatch
  have hc := cap_axis_logDerivative R (L R) Lr a K (2*(m-2)) hR hL hK hlog
  apply cap_axis_divergence_cancel R (L R) Lr K m hR hL
  have hnat : 2*(m-2)+1=(m-2)+(m-1) := by omega
  rw [hnat] at hc
  push_cast at hc
  rw [hc]
  ring

/-- Actual spherical angular density in g, including the cap singularity.
This equality is on the punctured angular interval, not at its endpoints. -/
theorem cap_angular_density_eq (m : ℕ) {g : ℝ} (hg : 0 < g) (hg2 : g < 2) :
    (g*(2-g))^((m-3:ℝ)/2)/Real.sqrt g =
      g^((m-4:ℝ)/2)*(2-g)^((m-3:ℝ)/2) := by
  rw [Real.mul_rpow hg.le (by linarith : 0 ≤ 2-g), Real.sqrt_eq_rpow]
  rw [mul_div_right_comm, ← Real.rpow_sub hg]
  congr 2
  ring

/-- The exact angular cap density is integrable for every spatial dimension
m≥3. This is where the strict dimensional restriction in the construction
enters, and does not assume a general polar coordinate integration formula. -/
theorem cap_angular_integrable (m : ℕ) (hm : 3 ≤ m) :
    IntervalIntegrable (fun g : ℝ => g^((m-4:ℝ)/2)*(2-g)^((m-3:ℝ)/2))
      volume 0 2 := by
  have hmR : (3:ℝ) ≤ m := by exact_mod_cast hm
  have h1 : -1 < (m-4:ℝ)/2 := by linarith
  have h2 : 0 ≤ (m-3:ℝ)/2 := by linarith
  apply (intervalIntegrable_rpow' h1).mul_continuousOn
  exact ((continuous_const.sub continuous_id).rpow_const
    (fun _ => Or.inr h2)).continuousOn

/-- In dimension three the angular factor integrates to 2√2 (before the
sphere's 2π angular factor), as used in the explicit charge Q. -/
theorem cap_three_dim_angular_integral :
    (∫ g : ℝ in (0:ℝ)..2, g ^ (-(1/2):ℝ))=2*Real.sqrt 2 := by
  rw [integral_rpow (Or.inl (by norm_num : -1 < -(1/2:ℝ)))]
  norm_num [show -(1/2:ℝ)+1=1/2 by ring, Real.zero_rpow]
  rw [Real.sqrt_eq_rpow]
  ring

/-- Radial Jacobian cancellation: the cap's singular radial power is
exactly R^{-(m-1)} and cancels R^{m-1} for all R>0. -/
theorem cap_radial_jacobian_cancel (R : ℝ) (m : ℕ) (hR : 0 < R) :
    R^(m-1)*(1/R^(m-1))=1 := by
  field_simp

#print axioms cap_matched_log_derivative
#print axioms cap_matched_axis_divergence
#print axioms cap_angular_density_eq
#print axioms cap_angular_integrable
#print axioms cap_three_dim_angular_integral
#print axioms cap_radial_jacobian_cancel
end BornInfeldAtomicCaps

