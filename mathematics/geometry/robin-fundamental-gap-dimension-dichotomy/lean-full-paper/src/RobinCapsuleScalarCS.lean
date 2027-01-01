import RobinCapsuleAxialTraceBounds
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal Interval
namespace RobinFull
set_option maxHeartbeats 1500000
theorem cap_integral_sq_CS {l r:ℝ} (hlr:l<r) {g:ℝ→ℝ} (hg:Continuous g):
    (∫ x in Ioo l r,g x)^2≤(r-l)*(∫ x in Ioo l r,g x^2) := by
  let m:ℝ:=(∫ x in Ioo l r,g x)/(r-l)
  have hI:IntegrableOn g (Ioo l r):=hg.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hI2:IntegrableOn (fun x=>g x^2) (Ioo l r):=(hg.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hm:IntegrableOn (fun _:ℝ=>m^2) (Ioo l r):=integrable_const _
  have H:=integral_nonneg (μ:=volume.restrict (Ioo l r)) (f:=fun x=>(g x-m)^2) (fun _=>sq_nonneg _)
  have E:(fun x=>(g x-m)^2)=(fun x=>g x^2-(2*m)*g x+m^2):=by funext x;ring
  rw [E] at H
  have h3:IntegrableOn (fun x=>g x^2-2*m*g x) (Ioo l r):=hI2.sub (hI.const_mul (2*m))
  rw [integral_add h3 hm,integral_sub hI2 (hI.const_mul (2*m)),integral_const_mul,integral_const,Measure.real,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioo,ENNReal.toReal_ofReal (sub_nonneg.mpr hlr.le),smul_eq_mul] at H
  unfold m at H
  have H' : 0 ≤ (r-l)*((∫ x in Ioo l r,g x^2)-(2*((∫ x in Ioo l r,g x)/(r-l)))*(∫ x in Ioo l r,g x)+(r-l)*((∫ x in Ioo l r,g x)/(r-l))^2) := mul_nonneg (sub_nonneg.mpr hlr.le) H
  have H'' : (r-l)*((∫ x in Ioo l r,g x^2)-(2*((∫ x in Ioo l r,g x)/(r-l)))*(∫ x in Ioo l r,g x)+(r-l)*((∫ x in Ioo l r,g x)/(r-l))^2)=(r-l)*(∫ x in Ioo l r,g x^2)-(∫ x in Ioo l r,g x)^2:=by field_simp [sub_ne_zero.mpr hlr.ne']; ring
  rw [H''] at H'
  linarith
theorem cap_axial_point_sq {l r:ℝ} (hlr:l<r) {g:ℝ→ℝ} (hg:ContDiff ℝ 1 g):
    (g r-g l)^2≤(r-l)*(∫ x in Ioo l r,(deriv g x)^2) := by
  have hc:=hg.continuous_deriv (by simp)
  have H:=cap_integral_sq_CS hlr hc
  have E:(∫ x in Ioo l r,deriv g x)=g r-g l:=by
    rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le hlr.le]
    exact intervalIntegral.integral_deriv_eq_sub (fun x _=>hg.differentiable (by simp) x) (hc.intervalIntegrable _ _)
  rwa [E] at H
#print axioms cap_integral_sq_CS
#print axioms cap_axial_point_sq
end RobinFull
