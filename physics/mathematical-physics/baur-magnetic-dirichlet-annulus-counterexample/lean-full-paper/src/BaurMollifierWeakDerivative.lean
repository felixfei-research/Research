import BaurPlaneMollifier
noncomputable section
open Real Set Filter MeasureTheory ContinuousLinearMap Metric Function
open scoped Topology ENNReal NNReal Convolution
namespace BaurAnnulus
set_option maxHeartbeats 1800000

theorem baur_lipschitz_IBP_complex {f:ℂ→ℂ} {K:ℝ≥0} (hf:LipschitzWith K f) (hfc:HasCompactSupport f)
    (hDiff:∀ᵐ z:ℂ ∂volume,DifferentiableAt ℝ f z)
    (φ:ℂ→ℝ) (hφ:ContDiff ℝ 1 φ) (hφc:HasCompactSupport φ) (v:ℂ) :
    (∫ z:ℂ,(φ z:ℂ)*baurPlaneD f v z)= -(∫ z:ℂ,(baurPlaneTestD φ v z:ℂ)*f z) := by
  have hI1 : Integrable (fun z:ℂ=>(φ z:ℂ)*baurPlaneD f v z) volume :=
    (baur_real_test_memLp hφ.continuous hφc).integrable_mul (actual_lipschitz_compact_fderiv_memLp f K hf hfc v)
  have hI2 : Integrable (fun z:ℂ=>(baurPlaneTestD φ v z:ℂ)*f z) volume :=
    (baur_real_test_memLp (baur_plane_testD_cont hφ v) (hφc.fderiv_apply ℝ v)).integrable_mul
      (show MemLp f 2 volume from hf.continuous.memLp_of_hasCompactSupport hfc)
  apply Complex.ext
  · rw [Complex.neg_re]
    change RCLike.re (∫ z:ℂ,(φ z:ℂ)*baurPlaneD f v z) = -RCLike.re (∫ z:ℂ,(baurPlaneTestD φ v z:ℂ)*f z)
    rw [←integral_re hI1,←integral_re hI2]
    change (∫ z:ℂ,((φ z:ℂ)*baurPlaneD f v z).re) = -(∫ z:ℂ,((baurPlaneTestD φ v z:ℂ)*f z).re)
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    simpa [baurPlaneD,baurPlaneTestD,Complex.reCLM,mul_comm] using
      actual_lipschitz_compact_projection_weak_IBP f K hf hfc hDiff Complex.reCLM v φ hφ hφc
  · rw [Complex.neg_im]
    change RCLike.im (∫ z:ℂ,(φ z:ℂ)*baurPlaneD f v z) = -RCLike.im (∫ z:ℂ,(baurPlaneTestD φ v z:ℂ)*f z)
    rw [←integral_im hI1,←integral_im hI2]
    change (∫ z:ℂ,((φ z:ℂ)*baurPlaneD f v z).im) = -(∫ z:ℂ,((baurPlaneTestD φ v z:ℂ)*f z).im)
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    simpa [baurPlaneD,baurPlaneTestD,Complex.imCLM,mul_comm] using
      actual_lipschitz_compact_projection_weak_IBP f K hf hfc hDiff Complex.imCLM v φ hφ hφc

def baurReflectTranslate (x:ℂ):ℂ≃ₜℂ :=
  { toFun:=fun y=>x-y, invFun:=fun y=>x-y,
    left_inv:=fun y=>sub_sub_cancel x y,right_inv:=fun y=>sub_sub_cancel x y,
    continuous_toFun:=by fun_prop,continuous_invFun:=by fun_prop }

theorem baur_testD_reflected (f:ℂ→ℝ) (hf:ContDiff ℝ 1 f) (x y v:ℂ):
    baurPlaneTestD (fun y=>f (x-y)) v y= -baurPlaneTestD f v (x-y) := by
  have h1:HasFDerivAt (fun y:ℂ=>x-y) (-(ContinuousLinearMap.id ℝ ℂ)) y := by
    simpa using (hasFDerivAt_const (𝕜:=ℝ) x y).sub (hasFDerivAt_id (𝕜:=ℝ) y)
  have h2:=((hf.differentiable (by norm_num) (x-y)).hasFDerivAt.comp y h1).fderiv
  unfold baurPlaneTestD
  rw [show fderiv ℝ (fun z=>f (x-z)) y=_ from h2]
  simp

theorem baur_mollify_reverse (δ:ℝ) (hδ:0<δ) (n:ℕ) (f:ℂ→ℂ):
    baurMollify δ hδ n f=f ⋆[baurMollBilinear.flip,volume] baurMollKernel δ hδ n := by
  funext x
  rw [baurMollify,convolution_eq_swap,convolution_def]
  rfl

theorem baur_mollify_weak_derivative (δ:ℝ) (hδ:0<δ) (n:ℕ) {f:ℂ→ℂ} {K:ℝ≥0}
    (hf:LipschitzWith K f) (hfc:HasCompactSupport f) (hd:∀ᵐ z:ℂ ∂volume,DifferentiableAt ℝ f z)
    (x v:ℂ):
    baurPlaneD (baurMollify δ hδ n f) v x=baurMollify δ hδ n (baurPlaneD f v) x := by
  let A:=baurMollKernel δ hδ n
  have hA:ContDiff ℝ 1 A := (baur_moll_kernel_smooth δ hδ n).of_le
    (WithTop.coe_le_coe.mpr (show (1:ℕ∞)≤⊤ from le_top))
  have hAc:HasCompactSupport A := baur_moll_kernel_compact δ hδ n
  have hφ:ContDiff ℝ 1 (fun y=>A (x-y)):=hA.comp (by fun_prop)
  have hφc:HasCompactSupport (fun y=>A (x-y)):=hAc.comp_homeomorph (baurReflectTranslate x)
  have H:=baur_lipschitz_IBP_complex hf hfc hd (fun y=>A (x-y)) hφ hφc v
  simp_rw [baur_testD_reflected A hA x _ v,Complex.ofReal_neg,neg_mul,integral_neg,neg_neg] at H
  have hLoc:LocallyIntegrable f volume := (hf.continuous.memLp_of_hasCompactSupport hfc (p:=2)).locallyIntegrable (by norm_num)
  have hda:=hAc.hasFDerivAt_convolution_right baurMollBilinear.flip hLoc hA x
  unfold baurPlaneD
  rw [baur_mollify_reverse δ hδ n f,hda.fderiv]
  rw [convolution_precompR_apply _ hLoc (hAc.fderiv ℝ) (hA.continuous_fderiv (by norm_num)) x v]
  rw [baur_mollify_reverse δ hδ n (fun z=>fderiv ℝ f z v)]
  simp only [convolution_def,baurMollBilinear,ContinuousLinearMap.flip_apply,lsmul_apply,Complex.real_smul]
  exact H.symm

theorem baur_mollify_derivative_L2 (δ:ℝ) (hδ:0<δ) {f:ℂ→ℂ} {K:ℝ≥0}
    (hf:LipschitzWith K f) (hc:HasCompactSupport f) (hd:∀ᵐ z:ℂ ∂volume,DifferentiableAt ℝ f z)
    (v:ℂ):
    Tendsto (fun n=>baurPlaneToLp (baurPlaneD (baurMollify δ hδ n f) v)) atTop
      (𝓝 (baurPlaneToLp (baurPlaneD f v))) := by
  have hMem:MemLp (baurPlaneD f v) 2 volume:=actual_lipschitz_compact_fderiv_memLp f K hf hc v
  have hC:HasCompactSupport (baurPlaneD f v):=hc.fderiv_apply ℝ v
  have hB (z:ℂ):‖baurPlaneD f v z‖≤(K:ℝ)*‖v‖ :=
    ((fderiv ℝ f z).le_opNorm v).trans (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hf) (norm_nonneg _))
  have H:=baur_mollify_L2_bounded_compact δ hδ (baurPlaneD f v) hMem hC _ hB
  convert H using 1
  funext n
  congr 1
  funext x
  exact baur_mollify_weak_derivative δ hδ n hf hc hd x v

#print axioms baur_lipschitz_IBP_complex
#print axioms baur_mollify_weak_derivative
#print axioms baur_mollify_derivative_L2
end BaurAnnulus
