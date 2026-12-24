import BaurExplicitAllTrialSigns
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Set Real Filter intervalIntegral
noncomputable section
namespace BaurAnnulus

def hprime : ℝ := -1/b
def coeff (m : ℕ) : ℝ := (b-(m:ℝ)-1)/b
def pprime (m : ℕ) (x : ℝ) : ℝ := ((m:ℝ)+1)*w m x-p m x

theorem physical_p_derivative (m : ℕ) (x : ℝ) :
    HasDerivAt (p m) (pprime m x) x := by
  have hpow := (hasDerivAt_id x).pow (m+1)
  have he := ((hasDerivAt_id x).neg).exp
  unfold p pprime w
  convert hpow.mul he using 1
  simp [Nat.cast_succ, Pi.pow_apply,p,pow_succ]
  ring

theorem physical_h_derivative (x : ℝ) : HasDerivAt h hprime x := by
  unfold h hprime
  convert ((hasDerivAt_id x).div_const b).const_sub 1 using 1
  simp [div_eq_mul_inv]

/-- The exact residual of the physical affine witness, (L_m−1)h. -/
theorem physical_affine_residual (m : ℕ) (x : ℝ) :
    -(pprime m x)*hprime - w m x*h x = -coeff m * w m x := by
  have hb : b ≠ 0 := by linarith [b_bounds.1]
  have heq : p m x = x*w m x := by unfold p w; rw [pow_succ]; ring
  unfold pprime hprime h coeff
  rw [heq]
  field_simp
  ring

def boundaryPrimitive (m : ℕ) (eta : ℝ→ℝ) (x : ℝ) :=
    p m x * h x * hprime * (eta x)^2

def qDensity (m : ℕ) (eta deta : ℝ→ℝ) (x : ℝ) :=
    p m x * (hprime*eta x+h x*deta x)^2

def nDensity (m : ℕ) (eta : ℝ→ℝ) (x : ℝ) :=
    w m x * (h x*eta x)^2

def costDensity (m : ℕ) (deta : ℝ→ℝ) (x : ℝ) :=
    p m x * (h x)^2 * (deta x)^2

theorem physical_trial_boundary_derivative (m : ℕ) (eta deta : ℝ→ℝ) (x : ℝ)
    (he : HasDerivAt eta (deta x) x) :
    HasDerivAt (boundaryPrimitive m eta)
      (qDensity m eta deta x-nDensity m eta x+
        coeff m*(w m x*h x*(eta x)^2)-costDensity m deta x) x := by
  have hh := physical_h_derivative x
  have hp := physical_p_derivative m x
  have hD := (((hp.mul hh).mul_const hprime).mul (he.pow 2))
  unfold boundaryPrimitive
  convert hD using 1
  unfold qDensity nDensity costDensity
  simp only [Pi.pow_apply, Pi.mul_apply,Nat.cast_ofNat,show (2:ℕ)-1=1 by decide,pow_one, mul_one]
  have hres := physical_affine_residual m x
  have hr : pprime m x*hprime = coeff m*w m x - w m x*h x := by linarith
  -- isolate the p' h' term before exact algebra
  calc
    _ = (pprime m x*hprime)*(h x*(eta x)^2) + p m x*hprime^2*(eta x)^2 +
      2*p m x*h x*hprime*eta x*deta x := by rw [hr]; ring
    _ = _ := by ring

theorem physical_explicit_interval_ibp (m : ℕ) (eta deta : ℝ→ℝ) (l u : ℝ)
    (he : ∀ x∈uIcc l u, HasDerivAt eta (deta x) x)
    (hq : IntervalIntegrable (qDensity m eta deta) volume l u)
    (hn : IntervalIntegrable (nDensity m eta) volume l u)
    (hm : IntervalIntegrable (fun x=> w m x*h x*(eta x)^2) volume l u)
    (hc : IntervalIntegrable (costDensity m deta) volume l u) :
    (∫ x in l..u, qDensity m eta deta x)-(∫ x in l..u, nDensity m eta x) =
      -coeff m*(∫ x in l..u, w m x*h x*(eta x)^2) +
      (∫ x in l..u, costDensity m deta x) +
      boundaryPrimitive m eta u-boundaryPrimitive m eta l := by
  have hder := fun x hx => physical_trial_boundary_derivative m eta deta x (he x hx)
  have hi := ((hq.sub hn).add (hm.const_mul (coeff m))).sub hc
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hi
  rw [intervalIntegral.integral_sub ((hq.sub hn).add (hm.const_mul (coeff m))) hc,
      intervalIntegral.integral_add (hq.sub hn) (hm.const_mul (coeff m)),
      intervalIntegral.integral_sub hq hn, intervalIntegral.integral_const_mul] at hFTC
  linarith

#print axioms BaurAnnulus.physical_p_derivative
#print axioms BaurAnnulus.physical_affine_residual
#print axioms BaurAnnulus.physical_trial_boundary_derivative
#print axioms BaurAnnulus.physical_explicit_interval_ibp
end BaurAnnulus
