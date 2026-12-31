import SteklovRadialFTC

noncomputable section
open Set MeasureTheory
open scoped Interval
namespace SharpSteklov

theorem steklov_interval_FTC_gap {a b : ℝ} (hab : a<b) (f df : ℝ→ℝ)
    (hf : Continuous f) (hd : Continuous df)
    (hderiv : ∀ x,HasDerivAt f (df x) x) :
    (f b-f a)^2≤(b-a)*(∫ x in a..b,(df x)^2) := by
  let L:=b-a
  let A:=∫ x in a..b,df x
  let c:=A/L
  have hL : 0<L:=sub_pos.mpr hab
  have hI : A=f b-f a := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _=>hderiv x) (hd.intervalIntegrable _ _)
  have hpos : 0≤∫ x in a..b,(df x-c)^2 := by
    apply intervalIntegral.integral_nonneg hab.le
    exact fun _ _=>sq_nonneg _
  have he : (fun x=>(df x-c)^2)=fun x=>(df x)^2-2*c*df x+c^2:=by
    funext x;ring
  rw [he,intervalIntegral.integral_add
    (((hd.pow 2).sub (continuous_const.mul hd)).intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _),intervalIntegral.integral_sub
    ((hd.pow 2).intervalIntegrable _ _) ((continuous_const.mul hd).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const] at hpos
  change 0≤(∫ x in a..b,(df x)^2)-2*c*A+L*c^2 at hpos
  have H := mul_nonneg hL.le hpos
  have hc : L*c=A := by unfold c; field_simp
  have H' : A^2≤L*(∫ x in a..b,(df x)^2) := by
    calc
      _ = L*(2*c*A-L*c^2) := by
        rw [show L*(2*c*A-L*c^2)=2*(L*c)*A-(L*c)^2 by ring,hc]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hL.le
  simpa [hI,L] using H'

#print axioms steklov_interval_FTC_gap
end SharpSteklov
