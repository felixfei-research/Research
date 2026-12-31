import SteklovRadialFTC
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

noncomputable section
open Set MeasureTheory
open scoped ENNReal Interval
namespace SharpSteklov

/-- Weighted trace interpolation with arbitrary small coefficient in
the derivative term. It is obtained on the outer radial shell. -/
theorem steklov_weighted_radial_trace {R m M δ : ℝ}
    (hm : 0<m) (hmR : m≤R) (hRM : R≤M) (hδ : 0<δ) (hδ2 : δ≤1/2)
    (f df : ℝ→ℝ) (hf : Continuous f) (hd : Continuous df)
    (hderiv : ∀ x, HasDerivAt f (df x) x) :
    (δ*m^2)*(f R)^2 ≤
      4*(∫ x in (0:ℝ)..R,x*(f x)^2)+
      2*δ^2*M^2*(∫ x in (0:ℝ)..R,x*(df x)^2) := by
  let a:=(1-δ)*R
  have hR : 0<R:=hm.trans_le hmR
  have ha : 0≤a:=mul_nonneg (by linarith) hR.le
  have haR : a<R:=by dsimp [a]; nlinarith [mul_pos hδ hR]
  have hma : m/2≤a := by
    dsimp [a]
    calc
      _ ≤ (1/2)*R := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hR.le
  have hlen : R-a=δ*R := by dsimp [a]; ring
  have H := steklov_radial_endpoint haR f df hf hd hderiv
  rw [hlen] at H
  have hF : Continuous (fun x=>x*(f x)^2) := by fun_prop
  have hD : Continuous (fun x=>x*(df x)^2) := by fun_prop
  have hQ : Continuous (fun x=>2*(f x)^2+(δ*R)^2*(df x)^2) := by fun_prop
  let Q : ℝ→ℝ := fun x=>4*(x*(f x)^2)+2*δ^2*M^2*(x*(df x)^2)
  have hQc : Continuous Q:=by dsimp [Q];fun_prop
  have H₁ : m*(∫ x in a..R,2*(f x)^2+(δ*R)^2*(df x)^2) ≤ ∫ x in a..R,Q x := by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on haR.le
    · exact (continuous_const.mul hQ).intervalIntegrable _ _
    · exact hQc.intervalIntegrable _ _
    intro x hx
    have hxM : m≤2*x := by linarith [hx.1,hma]
    have hx0 : 0≤x:=ha.trans hx.1
    have hM : 0≤M:=hR.le.trans hRM
    have hR2 : R^2≤M^2:=pow_le_pow_left₀ hR.le hRM 2
    have H₀ := mul_le_mul_of_nonneg_right hxM (sq_nonneg (f x))
    have H₂ : m*(δ*R)^2 ≤ 2*x*δ^2*M^2 := by
      calc
        _ = m*δ^2*R^2 := by ring
        _ ≤ (2*x)*δ^2*M^2 := by gcongr
    have H₃ := mul_le_mul_of_nonneg_right H₂ (sq_nonneg (df x))
    dsimp [Q]
    nlinarith
  have hQnon : ∀ x∈Icc (0:ℝ) R,0≤Q x := by
    intro x hx
    have hx0 : 0≤x := hx.1
    dsimp [Q]; positivity
  have H₂ : (∫ x in a..R,Q x) ≤ ∫ x in (0:ℝ)..R,Q x := by
    rw [←intervalIntegral.integral_add_adjacent_intervals (hQc.intervalIntegrable 0 a) (hQc.intervalIntegrable a R)]
    have h0 : 0≤∫ x in (0:ℝ)..a,Q x := by
      apply intervalIntegral.integral_nonneg ha
      exact fun x hx=>hQnon x ⟨hx.1,hx.2.trans haR.le⟩
    linarith
  have hcoef : δ*m^2*(f R)^2≤m*(δ*R*(f R)^2) := by
    have hh:=mul_le_mul_of_nonneg_right hmR (mul_nonneg hδ.le (mul_nonneg hm.le (sq_nonneg (f R))))
    nlinarith
  have HF := hcoef.trans ((mul_le_mul_of_nonneg_left H hm.le).trans (H₁.trans H₂))
  dsimp [Q] at HF
  rw [intervalIntegral.integral_add
    ((continuous_const.mul hF).intervalIntegrable _ _)
    ((continuous_const.mul hD).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at HF
  exact HF

#print axioms steklov_weighted_radial_trace
end SharpSteklov
