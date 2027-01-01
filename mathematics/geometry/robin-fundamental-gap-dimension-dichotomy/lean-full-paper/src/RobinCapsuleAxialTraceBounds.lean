import RobinFiberEndpointMean
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal Interval
namespace RobinFull
set_option maxHeartbeats 1500000
theorem cap_axial_trace_sq_bound {l r δ:ℝ} (hlr:l<r) (hδ:0<δ) {f:ℝ→ℝ} (hf:ContDiff ℝ 1 f):
    f l^2+f r^2≤(2/(r-l)+1/δ)*(∫ x in Ioo l r,f x^2)+δ*(∫ x in Ioo l r,(deriv f x)^2) := by
  have H:=slice_endpoint_mean_error hlr (hf.pow 2)
  change |f l^2+f r^2-(2/(r-l))*(∫ x in Ioo l r,f x^2)|≤_ at H
  have hD (x:ℝ):deriv (fun x=>f x^2) x=2*f x*deriv f x:=by
    change deriv (f^2) x=_
    rw [((hf.differentiable (by simp) x).hasDerivAt.pow 2).deriv];ring
  simp_rw [hD] at H
  have hfc:Continuous (fun x=>f x^2):=hf.continuous.pow 2
  have hdc:Continuous (deriv f):=hf.continuous_deriv (by simp)
  have hi:IntegrableOn (fun x=>|2*f x*deriv f x|) (Ioo l r):=(((continuous_const.mul hf.continuous).mul hdc).abs.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have h1:IntegrableOn (fun x=>1/δ*f x^2) (Ioo l r):=(continuous_const.mul hfc).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have h2:IntegrableOn (fun x=>δ*(deriv f x)^2) (Ioo l r):=(continuous_const.mul (hdc.pow 2)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have HI:(∫ x in Ioo l r,|2*f x*deriv f x|)≤(1/δ)*(∫ x in Ioo l r,f x^2)+δ*(∫ x in Ioo l r,(deriv f x)^2):=by
    rw [←integral_const_mul,←integral_const_mul,←integral_add h1 h2]
    apply integral_mono_ae hi (h1.add h2)
    exact ae_of_all _ fun x=>by
      change |2*f x*deriv f x|≤1/δ*f x^2+δ*(deriv f x)^2
      rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
      have HH:(2*|f x| * |deriv f x|-δ*(deriv f x)^2)≤f x^2/δ:=by
        apply (le_div_iff₀ hδ).2
        calc
          _ = f x^2 - (|f x|-δ*|deriv f x|)^2 := by rw [←sq_abs (f x), ←sq_abs (deriv f x)]; ring
          _ ≤ _ := sub_le_self _ (sq_nonneg _)
      rw [one_div,←div_eq_inv_mul]
      linarith
  have H' := (le_abs_self _).trans (H.trans HI)
  rw [add_mul]
  linarith
#print axioms cap_axial_trace_sq_bound
end RobinFull
