import LuRowlettActualNearMassLimit
open MeasureTheory Filter Set Real Metric
open scoped Topology ENNReal
namespace LuRowlettLogPotential
noncomputable section

def farKernel (r:ℝ) (w ζ:ℂ) : ℝ :=
  if 4*r<‖ζ‖ then Real.log ‖1-(r:ℂ)*w/ζ‖ else 0

def farMajorant (r:ℝ) (ζ:ℂ) : ℝ :=
  if 4*r<‖ζ‖ then 4*r/‖ζ‖ else 0

theorem absLogNearOne (x:ℝ) (hx:1/2≤x) : |Real.log x|≤2*|x-1| := by
  have hxpos:0<x:=by linarith
  have hlog:=Real.log_le_sub_one_of_pos hxpos
  by_cases h:x≤1
  · rw [abs_of_nonpos (Real.log_nonpos hxpos.le h),abs_of_nonpos (sub_nonpos.mpr h)]
    have hi:=Real.log_le_sub_one_of_pos (inv_pos.mpr hxpos)
    rw [Real.log_inv] at hi
    have hh:x⁻¹-1≤2*(1-x):=by
      rw [show x⁻¹-1=(1-x)/x by field_simp]
      apply (div_le_iff₀ hxpos).2
      nlinarith [mul_nonneg (show 0≤x-1/2 by linarith) (show 0≤1-x by linarith)]
    linarith
  · rw [abs_of_nonneg (Real.log_nonneg (le_of_not_ge h)),abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]
    linarith

theorem farKernelBound (r:ℝ) (hr:0<r) (w ζ:ℂ) (hw:w∈annulus) :
    |farKernel r w ζ|≤farMajorant r ζ := by
  unfold farKernel farMajorant
  split_ifs with h
  · have hζ:0<‖ζ‖:=by linarith
    have hw2:‖w‖≤2:=by exact hw.2.le
    have hn:‖(r:ℂ)*w/ζ‖≤2*r/‖ζ‖:=by
      rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
      exact div_le_div_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_left hw2 hr.le]) hζ.le
    have hn2:‖(r:ℂ)*w/ζ‖≤1/2:=hn.trans ((div_le_iff₀ hζ).2 (by linarith))
    have hd:|‖1-(r:ℂ)*w/ζ‖-1|≤‖(r:ℂ)*w/ζ‖:=by
      simpa using (abs_norm_sub_norm_le (1-(r:ℂ)*w/ζ) (1:ℂ))
    have hlow:1/2≤‖1-(r:ℂ)*w/ζ‖:=by linarith [(abs_le.mp hd).1]
    calc
      _≤2*|‖1-(r:ℂ)*w/ζ‖-1|:=absLogNearOne _ hlow
      _≤2*‖(r:ℂ)*w/ζ‖:=by linarith
      _≤_:=by rw [show 4*r/‖ζ‖=2*(2*r/‖ζ‖) by ring]; linarith
  · simp

theorem farMajorantBound (r:ℝ) (hr:0<r) (ζ:ℂ) : 0≤farMajorant r ζ ∧ farMajorant r ζ≤1 := by
  unfold farMajorant
  split_ifs with h
  · constructor
    · positivity
    · exact (div_le_one (by linarith)).2 h.le
  · simp

theorem farMajorantMeasurable (r:ℝ) : Measurable (farMajorant r) := by
  unfold farMajorant; exact Measurable.ite (measurableSet_lt measurable_const (continuous_norm.measurable)) (by fun_prop) measurable_const

theorem farKernelMeasurable (r:ℝ) (w:ℂ) : Measurable (farKernel r w) := by
  unfold farKernel; exact Measurable.ite (measurableSet_lt measurable_const (continuous_norm.measurable)) (by fun_prop) measurable_const

#print axioms farKernelBound
#print axioms farMajorantBound
end
end LuRowlettLogPotential
