import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

noncomputable section
open Set
namespace NonMongeCoulomb

/-- The correction (1-A r) to the harmonic normal field is enough to pay
for the complete cubic remainder of the actual smooth contact slack. -/
lemma corrected_normal_floor {V q r A c K : ℝ}
    (hr : 0≤r) (hA : 0≤A) (hc : 0<c) (hK : 0≤K)
    (hsmall : A*r≤1) (hcurvature : c*r^2≤q)
    (hTaylor : q-K*r^3≤2*V) (hChoose : K≤A*c) :
    (1-A*r)^2*q ≤ 2*V := by
  have hq : 0≤q := (by positivity : 0≤c*r^2).trans hcurvature
  have ht : 0≤A*r := mul_nonneg hA hr
  have hp : 0≤1-A*r := by linarith
  have hh := mul_le_mul_of_nonneg_left (show 1-A*r≤1 by linarith) hp
  have h1 := mul_le_mul_of_nonneg_right hh hq
  have h2 := mul_le_mul_of_nonneg_left hcurvature ht
  have h3 := mul_le_mul_of_nonneg_right hChoose (pow_nonneg hr 3)
  calc
    (1-A*r)^2*q ≤ (1-A*r)*q := by simpa [pow_two] using h1
    _ ≤ q-K*r^3 := by nlinarith only [h2,h3]
    _ ≤ _ := hTaylor

lemma true_slack_distance {V r c : ℝ} (hc : 0<c) (hV : c*r^2≤V)
    {h : ℝ} (hh : 0<h) :
    r ≤ h + V/(c*h) := by
  apply (le_of_sub_nonpos ?_)
  rw [sub_nonpos]
  have hs : r*h ≤ h^2+r^2 := by nlinarith only [sq_nonneg (r-h),sq_nonneg r,sq_nonneg h]
  have hm := mul_le_mul_of_nonneg_left hs hc.le
  have he := hm.trans (by nlinarith only [hV] : c*(h^2+r^2) ≤ c*h^2+V)
  have hch : 0<c*h := mul_pos hc hh
  have hh' := (le_div_iff₀ hch).2 (show (r-h)*(c*h)≤V by nlinarith only [he])
  linarith

/-- Exact scalar wave square; positive real field acts on each complex
spin component without altering the spin sum. -/
lemma complex_component_square (x y : ℂ) (s r : ℝ) :
    0 ≤ s^2*‖x‖^2+r^2*‖y‖^2+2*s*r*((star y)*x).re := by
  have hh := sq_nonneg ‖(s:ℂ)*x+(r:ℂ)*y‖
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hh
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.add_re,Complex.add_im,Complex.star_def,Complex.conj_re,Complex.conj_im,
    zero_mul,sub_zero,zero_add,Complex.normSq_apply] at hh ⊢
  nlinarith only [hh]

end NonMongeCoulomb
