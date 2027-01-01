import RobinConvexFiberPhysicalPoincare
import RobinAlignedAxialTrialBounds
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology Interval
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 950000
theorem slice_endpoint_mean_identity {l r : ℝ} (hlr : l<r) {f : ℝ→ℝ} (hf : ContDiff ℝ 1 f) :
    f l+f r-(2/(r-l))*(∫ y in Ioo l r,f y)=
      ∫ y in Ioo l r,((2*y-l-r)/(r-l))*deriv f y := by
  let g:=fun y : ℝ=>(2*y-l-r)/(r-l)
  have hg : ∀ y,HasDerivAt g (2/(r-l)) y:=fun y=>by
    unfold g
    convert ((((hasDerivAt_id y).const_mul 2).sub_const l).sub_const r).div_const (r-l) using 1 <;> simp
  have hgc : Continuous g:=by unfold g;fun_prop
  have hdc:=hf.continuous_deriv (by norm_num)
  have H:=intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt hgc.continuousOn hf.continuous.continuousOn
    (fun y _=>hg y) (fun y _=>(hf.differentiable (by norm_num) y).hasDerivAt)
    (continuous_const.intervalIntegrable (μ:=volume) l r) (hdc.intervalIntegrable l r)
  rw [intervalIntegral.integral_add ((continuous_const.mul hf.continuous).intervalIntegrable _ _)
    ((hgc.mul hdc).intervalIntegrable _ _),intervalIntegral.integral_const_mul] at H
  have hgl : g l= -1:=by dsimp [g];field_simp [sub_ne_zero.mpr hlr.ne'];ring
  have hgr : g r=1:=by dsimp [g];field_simp [sub_ne_zero.mpr hlr.ne'];ring
  rw [hgl,hgr,one_mul,neg_one_mul,intervalIntegral.integral_of_le hlr.le,
    intervalIntegral.integral_of_le hlr.le,integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo] at H
  linarith
theorem slice_endpoint_mean_error {l r : ℝ} (hlr : l<r) {f : ℝ→ℝ} (hf : ContDiff ℝ 1 f) :
    |f l+f r-(2/(r-l))*(∫ y in Ioo l r,f y)|≤∫ y in Ioo l r,|deriv f y| := by
  rw [slice_endpoint_mean_identity hlr hf]
  let g:=fun y : ℝ=>(2*y-l-r)/(r-l)
  have hg : Continuous g:=by unfold g;fun_prop
  have hd := hf.continuous_deriv (by norm_num)
  change ‖∫ y in Ioo l r,g y*deriv f y‖≤_
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_ae ((hg.mul hd).norm.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    (hd.abs.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
  rw [Real.norm_eq_abs,abs_mul]
  have hG : |g y|≤1 := by
    unfold g
    rw [abs_div,abs_of_pos (sub_pos.mpr hlr)]
    apply (div_le_iff₀ (sub_pos.mpr hlr)).mpr
    rw [one_mul]
    exact abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩
  simpa using mul_le_mul_of_nonneg_right hG (abs_nonneg (deriv f y))
#print axioms slice_endpoint_mean_identity
#print axioms slice_endpoint_mean_error
end RobinFull
