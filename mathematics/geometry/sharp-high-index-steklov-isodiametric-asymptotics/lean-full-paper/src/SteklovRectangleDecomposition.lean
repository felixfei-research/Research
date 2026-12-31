import SteklovRectangleSeries
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Interval
namespace SharpSteklov
open EndoConnected
set_option maxHeartbeats 3000000
def steklovRectShift (d : ℝ) (f : ℝ×ℝ→ℝ) : ℝ×ℝ→ℝ :=
  fun z=>f (z+(d,0))
theorem steklov_rect_shift_smooth (d : ℝ) {f : ℝ×ℝ→ℝ} (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (steklovRectShift d f) := hf.comp (contDiff_id.add contDiff_const)
theorem steklov_rect_shift_deriv (d : ℝ) {f : ℝ×ℝ→ℝ} (hf : ContDiff ℝ 1 f) (z w : ℝ×ℝ) :
    fderiv ℝ (steklovRectShift d f) z w=fderiv ℝ f (z+(d,0)) w := by
  have H:=((hf.differentiable (by norm_num)).differentiableAt (x:=z+(d,0))).hasFDerivAt.comp z
    ((hasFDerivAt_id (𝕜:=ℝ) z).add_const (d,0))
  rw [show fderiv ℝ (steklovRectShift d f) z = (fderiv ℝ f (z+(d,0))).comp (ContinuousLinearMap.id ℝ _) from H.fderiv]
  rfl
theorem steklov_rect_three_integral {a h : ℝ} (hh : 0<h) (ha : 4*h≤a)
    (g : ℝ→ℝ) (hg : Continuous g) :
    (∫ x in Icc 0 a,g x)=(∫ x in Icc 0 (2*h),g x)+
      (∫ x in Icc 0 (a-4*h),g (x+2*h))+(∫ x in Icc 0 (2*h),g (x+(a-2*h))) := by
  have ha0 : 0≤a:=by linarith
  have hh0 : 0≤2*h:=by linarith
  have hm0 : 0≤a-4*h:=by linarith
  simp only [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le ha0,
    ←intervalIntegral.integral_of_le hh0,←intervalIntegral.integral_of_le hm0]
  rw [intervalIntegral.integral_comp_add_right,intervalIntegral.integral_comp_add_right]
  simp only [zero_add]
  rw [show a-4*h+2*h=a-2*h by ring,show 2*h+(a-2*h)=a by ring]
  rw [intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable 0 (2*h)) (hg.intervalIntegrable (2*h) (a-2*h)),
    intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable 0 (a-2*h)) (hg.intervalIntegrable (a-2*h) a)]

theorem steklov_rect_three_bulk {a h b : ℝ} (hh : 0<h) (ha : 4*h≤a)
    (g : ℝ×ℝ→ℝ) (hg : Continuous g) :
    (∫ z,g z ∂endoRectVolume a b)=(∫ z,g z ∂endoRectVolume (2*h) b)+
      (∫ z,steklovRectShift (2*h) g z ∂endoRectVolume (a-4*h) b)+
      (∫ z,steklovRectShift (a-2*h) g z ∂endoRectVolume (2*h) b) := by
  let ν:=(volume:Measure ℝ).restrict (Icc 0 b)
  have hGL : Integrable g (endoRectVolume (2*h) b):=endo_rect_cont_integrable hg
  have hGM : Integrable (steklovRectShift (2*h) g) (endoRectVolume (a-4*h) b):=endo_rect_cont_integrable (hg.comp (continuous_id.add continuous_const))
  have hGR : Integrable (steklovRectShift (a-2*h) g) (endoRectVolume (2*h) b):=endo_rect_cont_integrable (hg.comp (continuous_id.add continuous_const))
  unfold endoRectVolume at *
  rw [integral_prod_symm _ (endo_rect_cont_integrable (a:=a) (b:=b) hg),integral_prod_symm _ hGL,
    integral_prod_symm _ hGM,integral_prod_symm _ hGR]
  rw [←integral_add hGL.integral_prod_right hGM.integral_prod_right]
  have hInt : Integrable (fun y=> (∫ x in Icc 0 (2*h),g (x,y))+(∫ x in Icc 0 (a-4*h),steklovRectShift (2*h) g (x,y))) ν := hGL.integral_prod_right.add hGM.integral_prod_right
  rw [←integral_add hInt hGR.integral_prod_right]
  apply integral_congr_ae
  exact ae_of_all _ (fun y=>by
    have H:=steklov_rect_three_integral hh ha (fun x=>g (x,y)) (hg.comp (continuous_id.prodMk continuous_const))
    simpa [steklovRectShift,Prod.mk_add_mk,add_zero] using H)

theorem steklov_rect_three_energy {a h b : ℝ} (hh : 0<h) (ha : 4*h≤a)
    (f : ℝ×ℝ→ℝ) (hf : ContDiff ℝ 1 f) :
    steklovRectEnergy a b f=steklovRectEnergy (2*h) b f+
      steklovRectEnergy (a-4*h) b (steklovRectShift (2*h) f)+
      steklovRectEnergy (2*h) b (steklovRectShift (a-2*h) f) := by
  unfold steklovRectEnergy
  simp_rw [steklov_rect_shift_deriv _ hf]
  exact steklov_rect_three_bulk hh ha _
    (((endo_rect_actual_partial_cont hf (1,0)).pow 2).add ((endo_rect_actual_partial_cont hf (0,1)).pow 2))

theorem steklov_rect_three_trace_le {a h b : ℝ} (hh : 0<h) (ha : 4*h≤a)
    (f : ℝ×ℝ→ℝ) (hf : Continuous f) :
    (∫ z,(f z)^2 ∂endoBoundaryVolume a b) ≤
      (∫ z,(f z)^2 ∂endoBoundaryVolume (2*h) b)+
      steklovRectLongTrace (a-4*h) b (steklovRectShift (2*h) f)+
      (∫ z,(steklovRectShift (a-2*h) f z)^2 ∂endoBoundaryVolume (2*h) b) := by
  rw [endo_boundary_integral (hf.pow 2),endo_boundary_integral (hf.pow 2),
    endo_boundary_integral ((show Continuous (steklovRectShift (a-2*h) f) from hf.comp (continuous_id.add continuous_const)).pow 2)]
  unfold steklovRectLongTrace
  have H0 := steklov_rect_three_integral hh ha (fun x=>(f (x,0))^2) ((hf.comp (continuous_id.prodMk continuous_const)).pow 2)
  have Hb := steklov_rect_three_integral hh ha (fun x=>(f (x,b))^2) ((hf.comp (continuous_id.prodMk continuous_const)).pow 2)
  simp only [steklovRectShift,Prod.mk_add_mk,add_zero,zero_add,show 2*h+(a-2*h)=a by ring] at *
  have H1 : 0≤∫ y in Icc (0:ℝ) b,(f (2*h,y))^2:=integral_nonneg (fun _=>sq_nonneg _)
  have H2 : 0≤∫ y in Icc (0:ℝ) b,(f (a-2*h,y))^2:=integral_nonneg (fun _=>sq_nonneg _)
  linarith only [H0,Hb,H1,H2]
#print axioms steklov_rect_three_bulk
#print axioms steklov_rect_three_energy
#print axioms steklov_rect_three_trace_le
end SharpSteklov
