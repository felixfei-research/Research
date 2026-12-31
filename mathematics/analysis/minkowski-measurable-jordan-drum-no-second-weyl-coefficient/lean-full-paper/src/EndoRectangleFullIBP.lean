import EndoLpRestrict
import EndoRectangleIBP
open Set Filter MeasureTheory
open scoped InnerProductSpace Topology
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1200000

theorem endo_rect_full_ibp_x {a b : ℝ} (ha : 0<a)
    {f φ : ℝ×ℝ→ℝ} (hf : ContDiff ℝ 1 f) (hφ : ContDiff ℝ 1 φ)
     :
    (∫ z, φ z*fderiv ℝ f z (1,0) ∂endoRectVolume a b) =
      (∫ y in Icc (0:ℝ) b, φ (a,y)*f (a,y)) - (∫ y in Icc (0:ℝ) b, φ (0,y)*f (0,y)) -
      (∫ z, (fderiv ℝ φ z (1,0))*f z ∂endoRectVolume a b) := by
  have hfc := hf.continuous
  have hφc := hφ.continuous
  let μ : Measure ℝ := volume.restrict (Icc 0 a)
  let ν : Measure ℝ := volume.restrict (Icc 0 b)
  have HI : Integrable (fun z => φ z*fderiv ℝ f z (1,0)) (μ.prod ν) :=
    endo_rect_cont_integrable (hφ.continuous.mul (endo_rect_actual_partial_cont hf _))
  have HJ : Integrable (fun z => fderiv ℝ φ z (1,0)*f z) (μ.prod ν) :=
    endo_rect_cont_integrable ((endo_rect_actual_partial_cont hφ _).mul hf.continuous)
  change (∫ z, φ z*fderiv ℝ f z (1,0) ∂μ.prod ν) =
    (∫ y,φ (a,y)*f (a,y) ∂ν) - (∫ y,φ (0,y)*f (0,y) ∂ν) - (∫ z, fderiv ℝ φ z (1,0)*f z ∂μ.prod ν)
  have IA : Integrable (fun y => φ (a,y)*f (a,y)) ν :=
    (show Continuous (fun y : ℝ => φ (a,y)*f (a,y)) by fun_prop).continuousOn.integrableOn_compact isCompact_Icc
  have IZ : Integrable (fun y => φ (0,y)*f (0,y)) ν :=
    (show Continuous (fun y : ℝ => φ (0,y)*f (0,y)) by fun_prop).continuousOn.integrableOn_compact isCompact_Icc
  rw [integral_prod_symm _ HI, integral_prod_symm _ HJ, ←integral_sub IA IZ]
  change _ = (∫ y,((fun y => φ (a,y)*f (a,y)) - (fun y => φ (0,y)*f (0,y))) y ∂ν) - _
  rw [←integral_sub (IA.sub IZ) HJ.integral_prod_right]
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
  rw [intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
    intervalIntegral.integral_of_le ha.le, intervalIntegral.integral_of_le ha.le,
    ←integral_Icc_eq_integral_Ioc, ←integral_Icc_eq_integral_Ioc] at H
  change (∫ x in Icc (0:ℝ) a,φ (x,y)*fderiv ℝ f (x,y) (1,0)) =
    φ (a,y)*f (a,y)-φ (0,y)*f (0,y)-(∫ x in Icc (0:ℝ) a,fderiv ℝ φ (x,y) (1,0)*f (x,y))
  linarith

theorem endo_rect_full_ibp_y {a b : ℝ} (hb : 0<b)
    {f φ : ℝ×ℝ→ℝ} (hf : ContDiff ℝ 1 f) (hφ : ContDiff ℝ 1 φ)
     :
    (∫ z, φ z*fderiv ℝ f z (0,1) ∂endoRectVolume a b) =
      (∫ x in Icc (0:ℝ) a, φ (x,b)*f (x,b)) - (∫ x in Icc (0:ℝ) a, φ (x,0)*f (x,0)) -
      (∫ z, (fderiv ℝ φ z (0,1))*f z ∂endoRectVolume a b) := by
  have hfc := hf.continuous
  have hφc := hφ.continuous
  let μ : Measure ℝ := volume.restrict (Icc 0 a)
  let ν : Measure ℝ := volume.restrict (Icc 0 b)
  have HI : Integrable (fun z => φ z*fderiv ℝ f z (0,1)) (μ.prod ν) :=
    endo_rect_cont_integrable (hφ.continuous.mul (endo_rect_actual_partial_cont hf _))
  have HJ : Integrable (fun z => fderiv ℝ φ z (0,1)*f z) (μ.prod ν) :=
    endo_rect_cont_integrable ((endo_rect_actual_partial_cont hφ _).mul hf.continuous)
  change (∫ z, φ z*fderiv ℝ f z (0,1) ∂μ.prod ν) =
    (∫ x,φ (x,b)*f (x,b) ∂μ) - (∫ x,φ (x,0)*f (x,0) ∂μ) - (∫ z, fderiv ℝ φ z (0,1)*f z ∂μ.prod ν)
  have IB : Integrable (fun x => φ (x,b)*f (x,b)) μ :=
    (show Continuous (fun x : ℝ => φ (x,b)*f (x,b)) by fun_prop).continuousOn.integrableOn_compact isCompact_Icc
  have IZ : Integrable (fun x => φ (x,0)*f (x,0)) μ :=
    (show Continuous (fun x : ℝ => φ (x,0)*f (x,0)) by fun_prop).continuousOn.integrableOn_compact isCompact_Icc
  rw [integral_prod _ HI, integral_prod _ HJ, ←integral_sub IB IZ]
  change _ = (∫ x,((fun x => φ (x,b)*f (x,b)) - (fun x => φ (x,0)*f (x,0))) x ∂μ) - _
  rw [←integral_sub (IB.sub IZ) HJ.integral_prod_left]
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
  rw [intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
    intervalIntegral.integral_of_le hb.le, intervalIntegral.integral_of_le hb.le,
    ←integral_Icc_eq_integral_Ioc, ←integral_Icc_eq_integral_Ioc] at H
  change (∫ y in Icc (0:ℝ) b,φ (x,y)*fderiv ℝ f (x,y) (0,1)) =
    φ (x,b)*f (x,b)-φ (x,0)*f (x,0)-(∫ y in Icc (0:ℝ) b,fderiv ℝ φ (x,y) (0,1)*f (x,y))
  linarith
#print axioms endo_rect_full_ibp_x
#print axioms endo_rect_full_ibp_y
end EndoConnected
