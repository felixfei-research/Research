import IDLAActualAbelianStack
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
open Real Set MeasureTheory intervalIntegral
noncomputable section
namespace IDLAPositiveAxis

/-- Eq.(6) after actual Fourier angular averaging, with radial Jacobian.
The geometric Fourier sum is encoded exactly by z/(1-z). -/
def probeRadialSquare (ρ u : ℝ) :=
  Real.pi*u/ρ^2*((u/ρ)^2/(1-(u/ρ)^2))

def probeVariationPrimitive (ρ u : ℝ) :=
  (Real.pi/2)*(-Real.log (1-(u/ρ)^2)-(u/ρ)^2)

/-- Actual derivative of the continuum diagonal variation primitive. -/
theorem probe_variation_derivative (ρ u : ℝ) (hρ : 0<ρ) (hu : |u|<ρ) :
    HasDerivAt (probeVariationPrimitive ρ) (probeRadialSquare ρ u) u := by
  have hr : |u/ρ|<1 := by rw [abs_div,abs_of_pos hρ]; exact (div_lt_one hρ).2 hu
  have hb : 0<1-(u/ρ)^2 := by
    nlinarith [(abs_lt.mp hr).1,(abs_lt.mp hr).2]
  have hdiv : HasDerivAt (fun x : ℝ => x/ρ) (1/ρ) u := (hasDerivAt_id u).div_const ρ
  have hsq : HasDerivAt (fun x : ℝ => (x/ρ)^2) (2*(u/ρ)/ρ) u := by
    convert hdiv.fun_pow 2 using 1 <;> ring
  have hbase := (hasDerivAt_const u (1:ℝ)).sub hsq
  have hlog := (Real.hasDerivAt_log hb.ne').comp u hbase
  unfold probeVariationPrimitive probeRadialSquare
  convert (hlog.neg.sub hsq).const_mul (Real.pi/2) using 1
  field_simp [hρ.ne',hb.ne']
  have hd : -u^2+ρ^2≠0 := by
    have hh := (sq_lt_sq₀ (abs_nonneg u) hρ.le).mpr hu
    rw [sq_abs] at hh
    linarith
  ring_nf
  field_simp [hd]
  ring

/-- The exact disk integral formula used to derive the π/2 reference
martingale variation constant, after the angular Fourier identity. -/
theorem exact_probe_diagonal_integral (ρ t : ℝ) (hρ : 0<ρ) (ht : 0≤t) (htt : t<ρ) :
    (∫ u in (0:ℝ)..t,probeRadialSquare ρ u)=
      (Real.pi/2)*(-Real.log (1-(t/ρ)^2)-(t/ρ)^2) := by
  have hpos (u : ℝ) (hu : u∈uIcc (0:ℝ) t) : |u|<ρ := by
    rw [uIcc_of_le ht] at hu
    rw [abs_of_nonneg hu.1]
    exact hu.2.trans_lt htt
  have hden (u : ℝ) (hu : u∈uIcc (0:ℝ) t) : 1-(u/ρ)^2≠0 := by
    have h := hpos u hu
    have h2 : |u/ρ|<1 := by rw [abs_div,abs_of_pos hρ]; exact (div_lt_one hρ).2 h
    nlinarith [(abs_lt.mp h2).1,(abs_lt.mp h2).2]
  have hc : ContinuousOn (probeRadialSquare ρ) (uIcc (0:ℝ) t) := by
    unfold probeRadialSquare
    apply ContinuousOn.mul (by fun_prop)
    apply ContinuousOn.div (by fun_prop) (by fun_prop) hden
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu => probe_variation_derivative ρ u hρ (hpos u hu)) hc.intervalIntegrable
  rw [h]
  simp [probeVariationPrimitive]

/-- The actual quadratic-corrected exponential inequality used for
the stopped reference, difference and last-window probe martingales. -/
theorem probe_exp_quadratic_bound (x : ℝ) (hx : |x|≤1/2) :
    Real.exp (x-x^2)≤1+x := by
  let F := fun y : ℝ => Real.log (1+y)-y+y^2
  have hxs := abs_le.mp hx
  have hD (y : ℝ) (hy : -1/2≤y) :
      HasDerivAt F (y*(1+2*y)/(1+y)) y := by
    have hb : 0<1+y := by linarith
    have h := (Real.hasDerivAt_log hb.ne').comp y ((hasDerivAt_id y).const_add 1)
    have hh := (h.sub (hasDerivAt_id y)).add ((hasDerivAt_id y).fun_pow 2)
    convert hh using 1
    simp only [id_eq,one_mul,Nat.cast_ofNat,show (2:ℕ)-1=1 by decide,pow_one,mul_one]
    field_simp [hb.ne']
    ring
  have hf0 : F 0=0 := by simp [F]
  have hF : 0≤F x := by
    by_cases hp : 0≤x
    · by_cases hzero : x=0
      · simp [hzero,hf0]
      have hlt : (0:ℝ)<x := lt_of_le_of_ne hp (Ne.symm hzero)
      obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope F (fun y => y*(1+2*y)/(1+y)) hlt
        (fun t ht => (hD t (by linarith [ht.1])).continuousAt.continuousWithinAt)
        (fun t ht => hD t (by linarith [ht.1]))
      have hnon : 0≤y*(1+2*y)/(1+y) := div_nonneg (mul_nonneg hy.1.le (by linarith [hy.1])) (by linarith [hy.1])
      rw [he,hf0,sub_zero,sub_zero] at hnon
      have hh := (le_div_iff₀ hlt).mp hnon
      linarith
    · have hlt : x<0 := lt_of_not_ge hp
      obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope F (fun y => y*(1+2*y)/(1+y)) hlt
        (fun t ht => (hD t (by linarith [hxs.1,ht.1])).continuousAt.continuousWithinAt)
        (fun t ht => hD t (by linarith [hxs.1,ht.1]))
      have hnum : y*(1+2*y)≤0 := mul_nonpos_of_nonpos_of_nonneg hy.2.le (by linarith [hxs.1,hy.1])
      have hnon : y*(1+2*y)/(1+y)≤0 := div_nonpos_of_nonpos_of_nonneg hnum (by linarith [hxs.1,hy.1])
      rw [he,hf0,zero_sub,zero_sub] at hnon
      have hp' : 0 < -x := by linarith
      have hh := (div_le_iff₀ hp').mp hnon
      linarith
  have hp : 0<1+x := by linarith
  have hlog : x-x^2≤Real.log (1+x) := by unfold F at hF; linarith
  exact (Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log hp)

#print axioms probe_variation_derivative
#print axioms exact_probe_diagonal_integral
#print axioms probe_exp_quadratic_bound
end IDLAPositiveAxis

