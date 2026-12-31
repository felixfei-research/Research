import EndoRectCoreLinear
open Set Filter MeasureTheory
open scoped InnerProductSpace Topology
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1200000

theorem endo_rect_ibp_x {a b : ℝ} (ha : 0<a)
    {f φ : ℝ×ℝ→ℝ} (hf : ContDiff ℝ 1 f) (hφ : ContDiff ℝ 1 φ)
    (hφ0 : ∀ y, φ (0,y)=0) (hφa : ∀ y, φ (a,y)=0) :
    (∫ z, φ z*fderiv ℝ f z (1,0) ∂endoRectVolume a b) =
      -(∫ z, (fderiv ℝ φ z (1,0))*f z ∂endoRectVolume a b) := by
  let μ : Measure ℝ := volume.restrict (Icc 0 a)
  let ν : Measure ℝ := volume.restrict (Icc 0 b)
  have HI : Integrable (fun z => φ z*fderiv ℝ f z (1,0)) (μ.prod ν) :=
    endo_rect_cont_integrable (hφ.continuous.mul (endo_rect_actual_partial_cont hf _))
  have HJ : Integrable (fun z => fderiv ℝ φ z (1,0)*f z) (μ.prod ν) :=
    endo_rect_cont_integrable ((endo_rect_actual_partial_cont hφ _).mul hf.continuous)
  change (∫ z, φ z*fderiv ℝ f z (1,0) ∂μ.prod ν) =
    -(∫ z, fderiv ℝ φ z (1,0)*f z ∂μ.prod ν)
  rw [integral_prod_symm _ HI, integral_prod_symm _ HJ, ← integral_neg]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  have c1 : Continuous (fun x => φ (x,y)*fderiv ℝ f (x,y) (1,0)) := by
    exact hφ.continuous.comp (continuous_id.prodMk continuous_const) |>.mul
      ((endo_rect_actual_partial_cont hf _).comp (continuous_id.prodMk continuous_const))
  have c2 : Continuous (fun x => fderiv ℝ φ (x,y) (1,0)*f (x,y)) := by
    exact (endo_rect_actual_partial_cont hφ _).comp (continuous_id.prodMk continuous_const) |>.mul
      (hf.continuous.comp (continuous_id.prodMk continuous_const))
  have D : ∀ x∈uIcc (0:ℝ) a, HasDerivAt (fun x => φ (x,y)*f (x,y))
      (φ (x,y)*fderiv ℝ f (x,y) (1,0)+fderiv ℝ φ (x,y) (1,0)*f (x,y)) x := by
    intro x _
    convert (endo_rect_actual_dx hφ x y).mul (endo_rect_actual_dx hf x y) using 1 <;> ring
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt D
      ((c1.add c2).intervalIntegrable 0 a)
  rw [hφa, hφ0, zero_mul, zero_mul, sub_self,
    intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
    intervalIntegral.integral_of_le ha.le, intervalIntegral.integral_of_le ha.le,
    ←integral_Icc_eq_integral_Ioc, ←integral_Icc_eq_integral_Ioc] at H
  exact eq_neg_of_add_eq_zero_left H

theorem endo_rect_ibp_y {a b : ℝ} (hb : 0<b)
    {f φ : ℝ×ℝ→ℝ} (hf : ContDiff ℝ 1 f) (hφ : ContDiff ℝ 1 φ)
    (hφ0 : ∀ x, φ (x,0)=0) (hφb : ∀ x, φ (x,b)=0) :
    (∫ z, φ z*fderiv ℝ f z (0,1) ∂endoRectVolume a b) =
      -(∫ z, (fderiv ℝ φ z (0,1))*f z ∂endoRectVolume a b) := by
  let μ : Measure ℝ := volume.restrict (Icc 0 a)
  let ν : Measure ℝ := volume.restrict (Icc 0 b)
  have HI : Integrable (fun z => φ z*fderiv ℝ f z (0,1)) (μ.prod ν) :=
    endo_rect_cont_integrable (hφ.continuous.mul (endo_rect_actual_partial_cont hf _))
  have HJ : Integrable (fun z => fderiv ℝ φ z (0,1)*f z) (μ.prod ν) :=
    endo_rect_cont_integrable ((endo_rect_actual_partial_cont hφ _).mul hf.continuous)
  change (∫ z, φ z*fderiv ℝ f z (0,1) ∂μ.prod ν) =
    -(∫ z, fderiv ℝ φ z (0,1)*f z ∂μ.prod ν)
  rw [integral_prod _ HI, integral_prod _ HJ, ← integral_neg]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  have c1 : Continuous (fun y => φ (x,y)*fderiv ℝ f (x,y) (0,1)) := by
    exact hφ.continuous.comp (continuous_const.prodMk continuous_id) |>.mul
      ((endo_rect_actual_partial_cont hf _).comp (continuous_const.prodMk continuous_id))
  have c2 : Continuous (fun y => fderiv ℝ φ (x,y) (0,1)*f (x,y)) := by
    exact (endo_rect_actual_partial_cont hφ _).comp (continuous_const.prodMk continuous_id) |>.mul
      (hf.continuous.comp (continuous_const.prodMk continuous_id))
  have D : ∀ y∈uIcc (0:ℝ) b, HasDerivAt (fun y => φ (x,y)*f (x,y))
      (φ (x,y)*fderiv ℝ f (x,y) (0,1)+fderiv ℝ φ (x,y) (0,1)*f (x,y)) y := by
    intro y _
    convert (endo_rect_actual_dy hφ x y).mul (endo_rect_actual_dy hf x y) using 1 <;> ring
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt D
      ((c1.add c2).intervalIntegrable 0 b)
  rw [hφb, hφ0, zero_mul, zero_mul, sub_self,
    intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
    intervalIntegral.integral_of_le hb.le, intervalIntegral.integral_of_le hb.le,
    ←integral_Icc_eq_integral_Ioc, ←integral_Icc_eq_integral_Ioc] at H
  exact eq_neg_of_add_eq_zero_left H
#print axioms endo_rect_ibp_x
#print axioms endo_rect_ibp_y
end EndoConnected
