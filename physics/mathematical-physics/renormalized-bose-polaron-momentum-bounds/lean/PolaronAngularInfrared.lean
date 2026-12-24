import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace BosePolaronActual

/-- Actual dispersion at radial momentum. -/
noncomputable def dispersion (c ξ r : ℝ) : ℝ :=
  Real.sqrt (c^2*r^2+ξ^2*r^4)

theorem actual_dispersion (c ξ r : ℝ) (hc : 0<c) (hξ : 0<ξ) (hr : 0<r) :
    c*r < dispersion c ξ r ∧ ξ*r^2 ≤ dispersion c ξ r ∧
    dispersion c ξ r-c*r = ξ^2*r^3/(Real.sqrt (c^2+ξ^2*r^2)+c) := by
  have hroot : 0 ≤ c^2+ξ^2*r^2 := by positivity
  have hs := Real.sq_sqrt hroot
  have hn := Real.sqrt_nonneg (c^2+ξ^2*r^2)
  have hfactor : dispersion c ξ r = r*Real.sqrt (c^2+ξ^2*r^2) := by
    unfold dispersion
    rw [show c^2*r^2+ξ^2*r^4=r^2*(c^2+ξ^2*r^2) by ring,
      Real.sqrt_mul (sq_nonneg r),Real.sqrt_sq_eq_abs,abs_of_pos hr]
  rw [hfactor]
  have hgt : c < Real.sqrt (c^2+ξ^2*r^2) := by nlinarith [mul_pos (sq_pos_of_pos hξ) (sq_pos_of_pos hr)]
  have hξ' : ξ*r ≤ Real.sqrt (c^2+ξ^2*r^2) := by nlinarith [mul_nonneg hξ.le hr.le]
  refine ⟨by nlinarith [mul_lt_mul_of_pos_left hgt hr], ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hξ' hr.le]
  · have hden : 0 < Real.sqrt (c^2+ξ^2*r^2)+c := by positivity
    apply (eq_div_iff hden.ne').2
    nlinarith [congrArg (fun x : ℝ => r*x) hs]

/-- Physical angular inequality for p≥2r, with q=|P−k| supplied by
the exact cosine law (t is the normalized angular cosine). -/
theorem actual_angular_slack (p q r t : ℝ)
    (hr : 0<r) (hp : 2*r≤p) (ht : |t|≤1)
    (hlo : p-r≤q) (hhi : q≤p+r)
    (hcos : q^2=p^2+r^2-2*p*r*t) :
    (2/3)*r*(1-|t|) ≤ r-|q-p| := by
  have htp := (le_abs_self t).trans ht
  have htm : -1 ≤ t := (abs_le.mp ht).1
  let z := (2/3)*r*(1-|t|)
  have hz : 0 ≤ z := by dsimp [z]; exact mul_nonneg (mul_nonneg (by norm_num) hr.le) (sub_nonneg.mpr ht)
  have hpl : 0 < p := by linarith
  have hdl : 0 ≤ q+p-r := by linarith
  have hdr : 0 ≤ p+r+q := by linarith
  have hden1 : q+p-r ≤ 3*p := by linarith
  have hden2 : p+r+q ≤ 3*p := by linarith
  have hmul1 := mul_le_mul_of_nonneg_left hden1 hz
  have hmul2 := mul_le_mul_of_nonneg_left hden2 hz
  have hab1 := mul_le_mul_of_nonneg_left (le_abs_self t) (show 0≤2*p*r by positivity)
  have hab2 := mul_le_mul_of_nonneg_left (neg_le_abs t) (show 0≤2*p*r by positivity)
  have hid1 : (q-(p-r))*(q+p-r)=2*p*r*(1-t) := by nlinarith
  have hid2 : ((p+r)-q)*(p+r+q)=2*p*r*(1+t) := by nlinarith
  have hstrict1 : 0<q+p-r := by linarith
  have hstrict2 : 0<p+r+q := by linarith
  have h1 : z≤q-(p-r) := by
    by_contra! h
    have hh := mul_lt_mul_of_pos_right h hstrict1
    dsimp [z] at hmul1 hh
    nlinarith
  have h2 : z≤p+r-q := by
    by_contra! h
    have hh := mul_lt_mul_of_pos_right h hstrict2
    dsimp [z] at hmul2 hh
    nlinarith
  change z≤r-|q-p|
  rw [le_sub_iff_add_le,add_comm,← le_sub_iff_add_le]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- The actual denominator slack combines angular and cubic terms uniformly
on every fixed compact radial interval. -/
theorem actual_ir_denominator (c ξ R p q r t : ℝ)
    (hc : 0<c) (hξ : 0<ξ) (hr : 0<r) (hR : r≤R)
    (hp : 2*r≤p) (ht : |t|≤1) (hlo : p-r≤q) (hhi : q≤p+r)
    (hcos : q^2=p^2+r^2-2*p*r*t) :
    let K := min ((2/3)*c) (ξ^2/(Real.sqrt (c^2+ξ^2*R^2)+c))
    0 < K ∧ K*(r*(1-|t|)+r^3) ≤ dispersion c ξ r-c*|q-p| := by
  dsimp
  have hRpos : 0<R := hr.trans_le hR
  have hden : 0<Real.sqrt (c^2+ξ^2*R^2)+c := by positivity
  have hk : 0<ξ^2/(Real.sqrt (c^2+ξ^2*R^2)+c) := div_pos (by positivity) hden
  refine ⟨lt_min (by positivity) hk,?_⟩
  have ha := actual_angular_slack p q r t hr hp ht hlo hhi hcos
  have hω := (actual_dispersion c ξ r hc hξ hr).2.2
  have hmon : Real.sqrt (c^2+ξ^2*r^2)+c ≤ Real.sqrt (c^2+ξ^2*R^2)+c := by
    apply add_le_add_right
    apply Real.sqrt_le_sqrt
    have hsq : r^2≤R^2 := by nlinarith
    exact add_le_add_left (mul_le_mul_of_nonneg_left hsq (sq_nonneg ξ)) _
  have hden' : 0<Real.sqrt (c^2+ξ^2*r^2)+c := by positivity
  have hdiv := div_le_div_of_nonneg_left (show 0≤ξ^2 by positivity) hden' hmon
  have hdiv' := mul_le_mul_of_nonneg_right hdiv (show 0≤r^3 by positivity)
  have hratio : ξ^2/(Real.sqrt (c^2+ξ^2*r^2)+c)*r^3 = ξ^2*r^3/(Real.sqrt (c^2+ξ^2*r^2)+c) := by ring
  have hA := mul_le_mul_of_nonneg_left ha hc.le
  have hminA := mul_le_mul_of_nonneg_right (min_le_left ((2/3)*c) (ξ^2/(Real.sqrt (c^2+ξ^2*R^2)+c))) (mul_nonneg hr.le (sub_nonneg.mpr ht))
  have hminB := mul_le_mul_of_nonneg_right (min_le_right ((2/3)*c) (ξ^2/(Real.sqrt (c^2+ξ^2*R^2)+c))) (show 0≤r^3 by positivity)
  rw [hratio] at hdiv'
  nlinarith

#print axioms BosePolaronActual.actual_dispersion
#print axioms BosePolaronActual.actual_angular_slack
#print axioms BosePolaronActual.actual_ir_denominator
/-- The weighted infrared angular integral in Eq.(IR), without imposing
a fictitious angular cutoff. -/
theorem actual_ir_angular_integral (r : ℝ) (hr : 0<r) :
    (∫ u in (0:ℝ)..1, 1/(u+r^2)^2) = 1/r^2-1/(1+r^2) := by
  have hder : ∀ u ∈ Set.uIcc (0:ℝ) 1,
      HasDerivAt (fun x : ℝ => - (x+r^2)⁻¹) (1/(u+r^2)^2) u := by
    intro u hu
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ)≤1)] at hu
    have hpos : 0<u+r^2 := add_pos_of_nonneg_of_pos hu.1 (sq_pos_of_pos hr)
    have h := (((hasDerivAt_id u).add_const (r^2)).inv hpos.ne').neg
    convert h using 1
    simp
    <;> ring
  have hi : IntervalIntegrable (fun u : ℝ => 1/(u+r^2)^2) MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_const.div (continuousOn_id.add continuousOn_const |>.pow 2)
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ)≤1)] at hx
    exact pow_ne_zero 2 (add_pos_of_nonneg_of_pos hx.1 (sq_pos_of_pos hr)).ne'
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hi
  simpa [one_div,sub_eq_add_neg,add_comm] using h

theorem actual_ir_radial_weight_bound (r : ℝ) (hr : 0<r) :
    0 ≤ r^2*(∫ u in (0:ℝ)..1, 1/(u+r^2)^2) ∧
    r^2*(∫ u in (0:ℝ)..1, 1/(u+r^2)^2) ≤ 1 := by
  rw [actual_ir_angular_integral r hr]
  have h1 : 0 < r^2 := sq_pos_of_pos hr
  have h2 : 0 < 1+r^2 := by positivity
  have he : r^2*(1/r^2-1/(1+r^2))=1/(1+r^2) := by
    field_simp
    ring
  rw [he]
  exact ⟨by positivity, (div_le_iff₀ h2).2 (by nlinarith)⟩

#print axioms BosePolaronActual.actual_ir_angular_integral
#print axioms BosePolaronActual.actual_ir_radial_weight_bound

end BosePolaronActual

