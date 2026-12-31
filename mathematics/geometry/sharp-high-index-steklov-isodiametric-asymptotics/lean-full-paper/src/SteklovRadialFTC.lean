import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

noncomputable section
open Set MeasureTheory
open scoped Interval
namespace SharpSteklov

/-- One-dimensional exact smooth endpoint estimate on an arbitrary
radial segment. No trace or Sobolev assumption is used. -/
theorem steklov_radial_endpoint {a b : ℝ} (hab : a<b) (f df : ℝ→ℝ)
    (hf : Continuous f) (hd : Continuous df)
    (hderiv : ∀ x, HasDerivAt f (df x) x) :
    (b-a)*(f b)^2 ≤
      ∫ x in a..b, 2*(f x)^2+(b-a)^2*(df x)^2 := by
  let P : ℝ→ℝ := fun x => (f x)^2+2*(x-a)*f x*df x
  have hp : Continuous P := by dsimp [P]; fun_prop
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun x => (x-a)*(f x)^2) (f':=P)
    (fun x _ => by
      convert ((hasDerivAt_id x).sub_const a).mul ((hderiv x).pow 2) using 1 <;>
        simp [P] <;> ring) (hp.intervalIntegrable a b)
  have hbound : (∫ x in a..b, P x) ≤
      ∫ x in a..b, 2*(f x)^2+(b-a)^2*(df x)^2 := by
    apply intervalIntegral.integral_mono_on hab.le
    · exact hp.intervalIntegrable _ _
    · exact (show Continuous (fun x => 2*(f x)^2+(b-a)^2*(df x)^2) by fun_prop).intervalIntegrable _ _
    intro x hx
    have h0 : 0 ≤ x-a := sub_nonneg.mpr hx.1
    have h1 : x-a ≤ b-a := sub_le_sub_right hx.2 _
    have h2 : (x-a)^2 ≤ (b-a)^2 := pow_le_pow_left₀ h0 h1 2
    have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (df x))
    have h4 := sq_nonneg (f x-(x-a)*df x)
    dsimp [P]
    nlinarith
  rw [hi] at hbound
  simpa using hbound

/-- Polar/square-chart weighted bulk control by the actual outer
endpoint and weighted derivative, obtained by differentiation of
rho^2 f^2. The singular rho=0 needs no cutoff or logarithm. -/
theorem steklov_radial_coercive {R : ℝ} (hR : 0<R) (f df : ℝ→ℝ)
    (hf : Continuous f) (hd : Continuous df)
    (hderiv : ∀ x, HasDerivAt f (df x) x) :
    (∫ x in (0:ℝ)..R, x*(f x)^2) ≤
      R^2*(f R)^2+R^2*(∫ x in (0:ℝ)..R, x*(df x)^2) := by
  let P : ℝ→ℝ := fun x => 2*x*(f x)^2+2*x^2*f x*df x
  have hp : Continuous P := by dsimp [P]; fun_prop
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun x => x^2*(f x)^2) (f':=P)
    (fun x _ => by
      convert ((hasDerivAt_id x).pow 2).mul ((hderiv x).pow 2) using 1 <;>
        simp [P] <;> ring) (hp.intervalIntegrable 0 R)
  have hbound : (∫ x in (0:ℝ)..R, x*(f x)^2-R^2*(x*(df x)^2)) ≤
      ∫ x in (0:ℝ)..R, P x := by
    apply intervalIntegral.integral_mono_on hR.le
    · exact (show Continuous (fun x => x*(f x)^2-R^2*(x*(df x)^2)) by fun_prop).intervalIntegrable _ _
    · exact hp.intervalIntegrable _ _
    intro x hx
    have hx0 : 0≤x := hx.1
    have hx1 : x≤R := hx.2
    have hx2 : x^2≤R^2 := pow_le_pow_left₀ hx0 hx1 2
    have hsq := sq_nonneg (f x+x*df x)
    have H := mul_nonneg hx0 hsq
    have H' := mul_le_mul_of_nonneg_right hx2 (mul_nonneg hx0 (sq_nonneg (df x)))
    dsimp [P]
    nlinarith
  rw [hi, intervalIntegral.integral_sub
    ((show Continuous (fun x => x*(f x)^2) by fun_prop).intervalIntegrable _ _)
    ((show Continuous (fun x => R^2*(x*(df x)^2)) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at hbound
  simp only [zero_pow (by decide : (2:ℕ)≠0),zero_mul,sub_zero] at hbound
  linarith

#print axioms steklov_radial_endpoint
#print axioms steklov_radial_coercive
end SharpSteklov
