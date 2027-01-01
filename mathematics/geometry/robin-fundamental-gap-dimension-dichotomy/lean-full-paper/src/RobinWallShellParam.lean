import RobinCrossCutPressure
noncomputable section
open Set Metric MeasureTheory Filter
open scoped NNReal ENNReal Topology Interval
namespace RobinFull
set_option maxHeartbeats 800000
theorem affine_shell_integral (a b : ℝ) (hab : a≤b) (F : ℝ→ℝ) :
    (∫ r in Ioo a b,F r)=(b-a)*∫ t in Ioo (0:ℝ) 1,F (a+(b-a)*t) := by
  by_cases he:a=b
  · subst b
    simp
  · have hpos : 0<b-a:=sub_pos.mpr (lt_of_le_of_ne hab he)
    have H := intervalIntegral.integral_comp_mul_add F (a:=(0:ℝ)) (b:=1) (c:=b-a) hpos.ne' a
    rw [mul_zero,zero_add,mul_one,sub_add_cancel] at H
    simp only [smul_eq_mul] at H
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),intervalIntegral.integral_of_le hab] at H
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm] at H
    have he' : (fun t : ℝ=>F ((b-a)*t+a))=(fun t=>F (a+(b-a)*t)) := by funext t; congr 1; ring
    rw [he'] at H
    have H' := congrArg (fun t : ℝ=>(b-a)*t) H
    change (b-a)*(∫ t in Ioo (0:ℝ) 1,F (a+(b-a)*t))=(b-a)*((b-a)⁻¹*(∫ r in Ioo a b,F r)) at H'
    rw [←mul_assoc,mul_inv_cancel₀ hpos.ne',one_mul] at H'
    exact H'.symm
#print axioms affine_shell_integral
end RobinFull
