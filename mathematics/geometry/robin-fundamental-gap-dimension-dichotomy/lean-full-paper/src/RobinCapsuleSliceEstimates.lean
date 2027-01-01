import RobinCapsuleCapScalar
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal Interval
namespace RobinFull
set_option maxHeartbeats 2000000
theorem cap_adjacent_Ioo {l m r:ℝ} (hlm:l<m) (hmr:m<r) {g:ℝ→ℝ} (hg:Continuous g):
    (∫ x in Ioo l m,g x)+(∫ x in Ioo m r,g x)=∫ x in Ioo l r,g x := by
  rw [←integral_Ioc_eq_integral_Ioo,←integral_Ioc_eq_integral_Ioo,←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le hlm.le,←intervalIntegral.integral_of_le hmr.le,←intervalIntegral.integral_of_le (hlm.le.trans hmr.le)]
  exact intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
theorem cap_full_slice_mass_bound {a r ε:ℝ} (ha:0<a) (hr:0<r) (hrε:r≤ε)
    {g:ℝ→ℝ} (hg:ContDiff ℝ 1 g):
    (∫ x in Ioo (-(a+r)) (a+r),g x^2)≤(∫ x in Ioo (-a) a,g x^2)+
      2*ε*(g (-a)^2+g a^2)+2*ε^2*(∫ x in Ioo (-(a+r)) (a+r),(deriv g x)^2) := by
  have h1:-(a+r)< -a:=by linarith
  have h2:a<a+r:=by linarith
  have h3:-a<a:=by linarith
  have H1:=cap_scalar_left_slice_mass h1 hg
  have H2:=cap_scalar_slice_mass h2 hg
  have E1:=cap_adjacent_Ioo h1 h3 (hg.continuous.pow 2)
  have E2:=cap_adjacent_Ioo (h1.trans h3) h2 (hg.continuous.pow 2)
  have hD:Continuous (fun x=>(deriv g x)^2):=(hg.continuous_deriv (by simp)).pow 2
  have D1:=cap_adjacent_Ioo h1 h3 hD
  have D2:=cap_adjacent_Ioo (h1.trans h3) h2 hD
  have hE:((∫ x in Ioo (-(a+r)) (-a),(deriv g x)^2)+(∫ x in Ioo a (a+r),(deriv g x)^2))≤
      ∫ x in Ioo (-(a+r)) (a+r),(deriv g x)^2:=by
    linarith [integral_nonneg (μ:=volume.restrict (Ioo (-a) a)) (f:=fun x=>(deriv g x)^2) (fun _=>sq_nonneg _)]
  have hs:0≤g (-a)^2+g a^2:=add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hε:0≤ε:=hr.le.trans hrε
  have he:0≤(∫ x in Ioo (-(a+r)) (a+r),(deriv g x)^2):=integral_nonneg (fun _=>sq_nonneg _)
  have hA:=mul_le_mul_of_nonneg_right hrε hs
  have hB:=mul_le_mul_of_nonneg_left hE (sq_nonneg r)
  have hC:=mul_le_mul_of_nonneg_right ((sq_le_sq₀ hr.le hε).2 hrε) he
  simp only [show -a- -(a+r)=r by ring,show a+r-a=r by ring] at H1 H2
  linarith
theorem cap_full_slice_end_diff {a r ε:ℝ} (ha:0<a) (hr:0<r) (hrε:r≤ε)
    {g:ℝ→ℝ} (hg:ContDiff ℝ 1 g):
    (g (-(a+r))-g (-a))^2+(g (a+r)-g a)^2≤ε*(∫ x in Ioo (-(a+r)) (a+r),(deriv g x)^2) := by
  have h1:-(a+r)< -a:=by linarith
  have h2:a<a+r:=by linarith
  have h3:-a<a:=by linarith
  have H1:=cap_axial_point_sq h1 hg
  have H2:=cap_axial_point_sq h2 hg
  rw [show (g (-a)-g (-(a+r)))^2=(g (-(a+r))-g (-a))^2 by ring] at H1
  simp only [show -a- -(a+r)=r by ring,show a+r-a=r by ring] at H1 H2
  have hD:Continuous (fun x=>(deriv g x)^2):=(hg.continuous_deriv (by simp)).pow 2
  have D1:=cap_adjacent_Ioo h1 h3 hD
  have D2:=cap_adjacent_Ioo (h1.trans h3) h2 hD
  have hE:((∫ x in Ioo (-(a+r)) (-a),(deriv g x)^2)+(∫ x in Ioo a (a+r),(deriv g x)^2))≤
      ∫ x in Ioo (-(a+r)) (a+r),(deriv g x)^2:=by
    linarith [integral_nonneg (μ:=volume.restrict (Ioo (-a) a)) (f:=fun x=>(deriv g x)^2) (fun _=>sq_nonneg _)]
  have he:0≤(∫ x in Ioo (-(a+r)) (a+r),(deriv g x)^2):=integral_nonneg (fun _=>sq_nonneg _)
  have hB:=mul_le_mul_of_nonneg_left hE hr.le
  have hC:=mul_le_mul_of_nonneg_right hrε he
  linarith
#print axioms cap_adjacent_Ioo
#print axioms cap_full_slice_mass_bound
#print axioms cap_full_slice_end_diff
end RobinFull
