import RobinPolarRadialReal
noncomputable section
open Set Metric MeasureTheory Filter
open scoped NNReal ENNReal Pointwise Topology Interval
namespace RobinFull

theorem normalized_shell_integral (R ε : ℝ) (hR : 0<R) (hε : 0<ε) (F : ℝ→ℝ) :
    ε⁻¹ * (∫ r in Ioo ((1-ε)*R) R,F r) =
      R * ∫ t in Ioo (0:ℝ) 1,F (R*(1-ε+ε*t)) := by
  have hle : (1-ε)*R≤R := by nlinarith
  have H := intervalIntegral.integral_comp_mul_add F
    (a := (0:ℝ)) (b := 1) (c:=R*ε) (mul_ne_zero hR.ne' hε.ne') (R*(1-ε))
  have h1 : R*ε*0+R*(1-ε)=(1-ε)*R := by ring
  have h2 : R*ε*1+R*(1-ε)=R := by ring
  rw [h1,h2] at H
  simp only [smul_eq_mul] at H
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),
      intervalIntegral.integral_of_le hle] at H
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm] at H
  have hE : (fun t : ℝ=>F (R*ε*t+R*(1-ε)))=(fun t : ℝ=>F (R*(1-ε+ε*t))) := by
    funext t
    congr 1
    ring
  rw [hE] at H
  rw [H]
  field_simp
#print axioms normalized_shell_integral
end RobinFull
