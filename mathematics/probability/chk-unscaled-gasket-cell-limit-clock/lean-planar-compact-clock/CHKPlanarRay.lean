import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
open Set MeasureTheory intervalIntegral
namespace CHKClock

/-- Polar Dirichlet energy on one ray: the sharp capacity bound follows by
integrating the nonnegative completed square. -/
theorem planar_radial_lower {a b : ℝ} (ha : 0<a) (hab : a<b)
    (D : ℝ→ℝ) (hD : IntervalIntegrable D volume a b)
    (hE : IntervalIntegrable (fun r => r*(D r)^2) volume a b) :
    (∫ r in a..b, D r)^2 / Real.log (b/a) ≤ ∫ r in a..b, r*(D r)^2 := by
  let J := ∫ r in a..b, D r
  let L := Real.log (b/a)
  let k := J/L
  have hb : 0<b := ha.trans hab
  have hL : 0<L := Real.log_pos ((one_lt_div ha).2 hab)
  have hi : IntervalIntegrable (fun r : ℝ => r⁻¹) volume a b :=
    (continuousOn_id.inv₀ (by intro x hx; rw [uIcc_of_le hab.le] at hx; exact (ha.trans_le hx.1).ne')).intervalIntegrable
  have hsum : IntervalIntegrable (fun r => r*(D r)^2-2*k*D r+k^2*r⁻¹) volume a b :=
    (hE.sub (hD.const_mul _)).add (hi.const_mul _)
  have hpos : 0≤∫ r in a..b, r*(D r)^2-2*k*D r+k^2*r⁻¹ := by
    apply integral_nonneg hab.le
    intro r hr
    have hr0 : 0<r := ha.trans_le hr.1
    have heq : r*D r^2-2*k*D r+k^2*r⁻¹ = r*(D r-k/r)^2 := by
      field_simp
      ring
    rw [heq]
    positivity
  rw [integral_add (hE.sub (hD.const_mul _)) (hi.const_mul _),
    integral_sub hE (hD.const_mul _),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    integral_inv_of_pos ha hb] at hpos
  change 0≤(∫ r in a..b, r*(D r)^2)-2*k*J+k^2*L at hpos
  have hopt : -2*k*J+k^2*L = -(J^2/L) := by
    dsimp [k]
    field_simp
    ring
  linarith only [hpos,hopt]

noncomputable def planarLogTrial (R r : ℝ) : ℝ :=
  if r≤1 then 1 else if r<R then Real.log (R/r)/Real.log R else 0

theorem planarLogTrial_derivative {R r : ℝ} (h1 : 1<r) (hR : r<R) :
    HasDerivAt (planarLogTrial R) (-(r⁻¹)/(Real.log R)) r := by
  have hpos : 0<r := zero_lt_one.trans h1
  have hRp : 0<R := hpos.trans hR
  have hL : Real.log R ≠ 0 := (Real.log_pos (h1.trans hR)).ne'
  have hh : HasDerivAt (fun y : ℝ => (Real.log R-Real.log y)/Real.log R)
      (-(r⁻¹)/Real.log R) r := by
    simpa using ((hasDerivAt_const r (Real.log R)).sub (Real.hasDerivAt_log hpos.ne')).div_const (Real.log R)
  apply hh.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds h1 hR] with y hy
  have hy0 : 0<y := zero_lt_one.trans hy.1
  simp [planarLogTrial,not_le.2 hy.1,hy.2,Real.log_div hRp.ne' hy0.ne']

theorem planar_log_radial_energy {R : ℝ} (hR : 1<R) :
    ∫ r in 1..R, r*((-(r⁻¹))/(Real.log R))^2 = (Real.log R)⁻¹ := by
  have hRp : 0<R := zero_lt_one.trans hR
  have hL : Real.log R ≠ 0 := (Real.log_pos hR).ne'
  calc
    _ = ∫ r : ℝ in 1..R, ((Real.log R)^2)⁻¹ * r⁻¹ := by
      apply integral_congr
      intro r hr
      rw [uIcc_of_le hR.le] at hr
      have hr0 : r≠0 := (zero_lt_one.trans_le hr.1).ne'
      field_simp
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,integral_inv_of_pos zero_lt_one hRp,div_one]
      field_simp

end CHKClock

