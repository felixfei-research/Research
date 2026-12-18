import RobinThinDomain
import Mathlib.Analysis.Calculus.Deriv.Add

open Set Filter MeasureTheory
open scoped Topology
namespace RobinThin

theorem oddCut_hasDerivAt {D x : ℝ} (hD : 0<D) (hx : |x|≠D/8) :
    HasDerivAt (oddCut D) (oddCutSlope D x) x := by
  by_cases h : |x|<D/8
  · have hd : HasDerivAt (fun y : ℝ => 8*y/D) (8/D) x := by
      simpa only [id_eq,mul_one] using ((hasDerivAt_id x).const_mul 8).div_const D
    rw [oddCutSlope,if_pos h]
    apply hd.congr_of_eventuallyEq
    filter_upwards [(continuous_abs.continuousAt (x:=x)).eventually_lt continuousAt_const h] with y hy
    have hh : |8*y/D|<1 := by
      rw [abs_div,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤8),abs_of_pos hD]
      exact (div_lt_one hD).mpr (by linarith)
    have hp := abs_lt.mp hh
    unfold oddCut
    rw [min_eq_right hp.2.le,max_eq_right hp.1.le]
  · have h' : D/8 < |x| := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hx)
    rw [oddCutSlope,if_neg h]
    by_cases hx' : x<0
    · have hd : HasDerivAt (fun _ : ℝ => (-1:ℝ)) 0 x := hasDerivAt_const _ _
      apply hd.congr_of_eventuallyEq
      filter_upwards [continuousAt_id.eventually_lt continuousAt_const hx',
        continuousAt_const.eventually_lt (continuous_abs.continuousAt (x:=x)) h'] with y hy hy'
      rw [abs_of_neg (show y<0 from hy)] at hy'
      have hp : 8*y/D≤ -1 := (div_le_iff₀ hD).mpr (by simp only [id_eq] at hy; linarith)
      unfold oddCut
      rw [min_eq_right (hp.trans (by norm_num)),max_eq_left hp]
    · have hx0 : 0<x := by
        rw [abs_of_nonneg (le_of_not_gt hx')] at h'
        exact (show 0<D/8 by positivity).trans h'
      have hd : HasDerivAt (fun _ : ℝ => (1:ℝ)) 0 x := hasDerivAt_const _ _
      apply hd.congr_of_eventuallyEq
      filter_upwards [continuousAt_const.eventually_lt continuousAt_id hx0,
        continuousAt_const.eventually_lt (continuous_abs.continuousAt (x:=x)) h'] with y hy hy'
      rw [abs_of_pos (show 0<y from hy)] at hy'
      have hp : 1≤8*y/D := (le_div_iff₀ hD).mpr (by linarith)
      unfold oddCut
      rw [min_eq_left hp,max_eq_right (by norm_num)]

theorem wall_hasDerivAt {D κ ε x : ℝ} (hx0 : x≠0) (hx : |x|≠D/4) :
    HasDerivAt (wall D κ ε) (wallSlope D κ ε x) x := by
  let q := κ/(Real.sqrt ε)
  by_cases h : |x|<D/4
  · by_cases hn : x<0
    · have hd : HasDerivAt (fun y : ℝ => Real.exp (q*(D/4+y)))
          (Real.exp (q*(D/4+x))*q) x := by
        simpa only [id_eq,mul_one] using ((hasDerivAt_id x).const_add (D/4) |>.const_mul q |>.exp)
      have hder : wallSlope D κ ε x=Real.exp (q*(D/4+x))*q := by
        unfold wallSlope wall q
        rw [if_pos h,if_pos hn,one_mul,abs_of_neg hn,max_eq_right (by rw [abs_of_neg hn] at h; linarith),
          sub_neg_eq_add,mul_comm]
      rw [hder]
      apply hd.congr_of_eventuallyEq
      filter_upwards [continuousAt_id.eventually_lt continuousAt_const hn,
        (continuous_abs.continuousAt (x:=x)).eventually_lt continuousAt_const h] with y hy hy'
      have hy0 : y<0 := hy
      unfold wall q
      rw [abs_of_neg hy0,max_eq_right (by rw [abs_of_neg hy0] at hy'; linarith),sub_neg_eq_add]
    · have hp : 0<x := lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm hx0)
      have hh : HasDerivAt (fun y : ℝ => q*(D/4-y)) (-q) x := by
        convert (hasDerivAt_const x (D/4)).sub (hasDerivAt_id x) |>.const_mul q using 1 <;> ring
      have hd := hh.exp
      have hder : wallSlope D κ ε x=Real.exp (q*(D/4-x))*(-q) := by
        unfold wallSlope wall q
        rw [if_pos h,if_neg hn,abs_of_pos hp,max_eq_right (by rw [abs_of_pos hp] at h; linarith)]
        ring
      rw [hder]
      apply hd.congr_of_eventuallyEq
      filter_upwards [continuousAt_const.eventually_lt continuousAt_id hp,
        (continuous_abs.continuousAt (x:=x)).eventually_lt continuousAt_const h] with y hy hy'
      have hy0 : 0<y := hy
      unfold wall q
      rw [abs_of_pos hy0,max_eq_right (by rw [abs_of_pos hy0] at hy'; linarith)]
  · have h' : D/4 < |x| := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hx)
    rw [wallSlope,if_neg h]
    apply (hasDerivAt_const x (1:ℝ)).congr_of_eventuallyEq
    filter_upwards [continuousAt_const.eventually_lt (continuous_abs.continuousAt (x:=x)) h'] with y hy
    exact (wall_outside hy.le).1

end RobinThin
