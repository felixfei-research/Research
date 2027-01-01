import RobinRadialGauge
import SteklovRadialFTC

noncomputable section
open Set MeasureTheory
open scoped ENNReal Interval
namespace RobinFull

theorem weighted_radial_trace (k : ℕ) {R m M δ : ℝ}
    (hm : 0<m) (hmR : m≤R) (hRM : R≤M) (hδ : 0<δ) (hδ2 : δ≤1/2)
    (f df : ℝ→ℝ) (hf : Continuous f) (hd : Continuous df)
    (hderiv : ∀ x, HasDerivAt f (df x) x) :
    (δ*m*(m/2)^k)*(f R)^2 ≤
      2*(∫ x in (0:ℝ)..R,x^k*(f x)^2)+
      δ^2*M^2*(∫ x in (0:ℝ)..R,x^k*(df x)^2) := by
  let a := (1-δ)*R
  let w := (m/2)^k
  have hw : 0≤w := by dsimp [w]; positivity
  have hR : 0<R := hm.trans_le hmR
  have hM : 0≤M := hR.le.trans hRM
  have ha : 0≤a := mul_nonneg (by linarith) hR.le
  have haR : a<R := by dsimp [a]; nlinarith [mul_pos hδ hR]
  have hma : m/2≤a := by
    dsimp [a]
    calc
      _ ≤ (1/2)*R := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hR.le
  have hlen : R-a=δ*R := by dsimp [a]; ring
  have H := SharpSteklov.steklov_radial_endpoint haR f df hf hd hderiv
  rw [hlen] at H
  have hF : Continuous (fun x => x^k*(f x)^2) := by fun_prop
  have hD : Continuous (fun x => x^k*(df x)^2) := by fun_prop
  have hQ : Continuous (fun x => 2*(f x)^2+(δ*R)^2*(df x)^2) := by fun_prop
  let Q : ℝ→ℝ := fun x => 2*(x^k*(f x)^2)+δ^2*M^2*(x^k*(df x)^2)
  have hQc : Continuous Q := by dsimp [Q];fun_prop
  have H₁ : w*(∫ x in a..R,2*(f x)^2+(δ*R)^2*(df x)^2) ≤ ∫ x in a..R,Q x := by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on haR.le
    · exact (continuous_const.mul hQ).intervalIntegrable _ _
    · exact hQc.intervalIntegrable _ _
    intro x hx
    have hx0 : 0≤x := ha.trans hx.1
    have hxM : w≤x^k := by
      dsimp [w]
      exact pow_le_pow_left₀ (by positivity) (hma.trans hx.1) _
    have hR2 : R^2≤M^2 := pow_le_pow_left₀ hR.le hRM 2
    have H₀ := mul_le_mul_of_nonneg_right hxM (sq_nonneg (f x))
    have H₂ : w*(δ*R)^2 ≤ x^k*δ^2*M^2 := by
      calc
        _ = w*δ^2*R^2 := by ring
        _ ≤ x^k*δ^2*M^2 := by gcongr
    have H₃ := mul_le_mul_of_nonneg_right H₂ (sq_nonneg (df x))
    dsimp [Q]
    nlinarith only [H₀,H₃]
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
  have hcoef : δ*m*w*(f R)^2 ≤ w*(δ*R*(f R)^2) := by
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmR hδ.le) hw) (sq_nonneg (f R))
    nlinarith only [hh]
  have HF := hcoef.trans ((mul_le_mul_of_nonneg_left H hw).trans (H₁.trans H₂))
  dsimp [Q,w] at HF
  rw [intervalIntegral.integral_add
    ((continuous_const.mul hF).intervalIntegrable _ _)
    ((continuous_const.mul hD).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at HF
  exact HF

#print axioms weighted_radial_trace
end RobinFull
