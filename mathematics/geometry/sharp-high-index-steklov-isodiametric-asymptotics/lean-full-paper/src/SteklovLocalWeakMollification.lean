import SteklovMollifierStrong

noncomputable section
open Set Metric MeasureTheory Filter ContinuousLinearMap Function
open scoped ENNReal Pointwise Topology NNReal ContDiff Convolution
namespace SharpSteklov
set_option maxHeartbeats 2000000

def SteklovWeakPartial (D : Set Plane) (f g : Plane→ℝ) (i : Fin 2) : Prop :=
  ∀ φ : Plane→ℝ,ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ⊆D →
    (∫ z in D,g z*φ z)=-(∫ z in D,f z*steklovPartial i φ z)

def steklovReflectTranslate (x : Plane) : Plane ≃ₜ Plane where
  toFun y:=x-y
  invFun y:=x-y
  left_inv y:=sub_sub_cancel x y
  right_inv y:=sub_sub_cancel x y
  continuous_toFun:=by fun_prop
  continuous_invFun:=by fun_prop

theorem steklov_partial_reflected {k : Plane→ℝ} (hk : ContDiff ℝ 1 k)
    (x y : Plane) (i : Fin 2) :
    steklovPartial i (fun z=>k (x-z)) y = -steklovPartial i k (x-y) := by
  have h1 : HasFDerivAt (fun z:Plane=>x-z) (-(ContinuousLinearMap.id ℝ Plane)) y := by
    simpa using (hasFDerivAt_const (𝕜:=ℝ) x y).sub (hasFDerivAt_id (𝕜:=ℝ) y)
  have h2 := ((hk.differentiable (by norm_num) (x-y)).hasFDerivAt.comp y h1).fderiv
  unfold steklovPartial
  rw [show fderiv ℝ (fun z=>k (x-z)) y=_ from h2]
  simp

theorem steklov_reflected_kernel_support (ε : ℝ) (hε : 0<ε) (x : Plane) :
    tsupport (fun y=>steklovMollKernel ε hε (x-y))⊆closedBall x ε := by
  apply closure_minimal _ isClosed_closedBall
  intro y hy
  have H : x-y∈Function.support (steklovMollKernel ε hε) := hy
  have hB := steklov_moll_kernel_support ε hε H
  rw [mem_ball,dist_zero_right] at hB
  rw [mem_closedBall,dist_comm,dist_eq_norm]
  exact hB.le

theorem steklov_mollify_convolution_swap (ε : ℝ) (hε : 0<ε) (f : Plane→ℝ) :
    steklovMollify ε hε f=f ⋆[lsmul ℝ ℝ,volume] steklovMollKernel ε hε := by
  funext x
  rw [steklov_mollify_reverse,convolution_def]
  apply integral_congr_ae
  exact ae_of_all _ fun y=>mul_comm _ _

theorem steklov_indicator_pair (D : Set Plane) (hD : MeasurableSet D) (f g : Plane→ℝ) :
    (∫ z,D.indicator f z*g z)=∫ z in D,f z*g z := by
  have h : (fun z=>D.indicator f z*g z)=D.indicator (fun z=>f z*g z) := by
    funext z
    by_cases hz:z∈D <;> simp [hz]
  rw [h,integral_indicator hD]

theorem steklov_local_mollify_derivative {D : Set Plane} (hD : IsOpen D)
    {f g : Plane→ℝ} (hf : MemLp f 2 (volume.restrict D)) (hg : MemLp g 2 (volume.restrict D))
    (i : Fin 2) (hw : SteklovWeakPartial D f g i) (ε : ℝ) (hε : 0<ε) {x : Plane}
    (hball : closedBall x ε⊆D) :
    steklovPartial i (steklovMollify ε hε (D.indicator f)) x =
      steklovMollify ε hε (D.indicator g) x := by
  let k:=steklovMollKernel ε hε
  have hk : ContDiff ℝ 1 k := (steklov_moll_kernel_smooth ε hε).of_le (by norm_num)
  have hks : HasCompactSupport k := steklov_moll_kernel_compact ε hε
  have hφ : ContDiff ℝ 1 (fun z=>k (x-z)) := hk.comp (by fun_prop)
  have hφs : HasCompactSupport (fun z=>k (x-z)) := hks.comp_homeomorph (steklovReflectTranslate x)
  have hφD : tsupport (fun z=>k (x-z))⊆D := (steklov_reflected_kernel_support ε hε x).trans hball
  have hi := hw _ hφ hφs hφD
  simp_rw [steklov_partial_reflected hk,mul_neg,integral_neg,neg_neg] at hi
  have hf0 : MemLp (D.indicator f) 2 volume := (memLp_indicator_iff_restrict hD.measurableSet).2 hf
  have hg0 : MemLp (D.indicator g) 2 volume := (memLp_indicator_iff_restrict hD.measurableSet).2 hg
  have hd := hks.hasFDerivAt_convolution_right (lsmul ℝ ℝ) (hf0.locallyIntegrable (by norm_num)) hk x
  unfold steklovPartial
  rw [steklov_mollify_convolution_swap ε hε (D.indicator f),hd.fderiv,
    convolution_precompR_apply _ (hf0.locallyIntegrable (by norm_num)) (hks.fderiv ℝ)
      (hk.continuous_fderiv (by norm_num)) x (EuclideanSpace.single i (1:ℝ)),
    steklov_mollify_reverse]
  simp only [convolution_def,lsmul_apply,smul_eq_mul]
  have he : (∫ t,(D.indicator f t)*fderiv ℝ k (x-t) (EuclideanSpace.single i (1:ℝ))) =
      ∫ t in D,f t*steklovPartial i k (x-t) := steklov_indicator_pair D hD.measurableSet f _
  rw [he]
  have he' : (∫ y,k (x-y)*D.indicator g y)=∫ y in D,g y*k (x-y) := by
    rw [show (fun y=>k (x-y)*D.indicator g y)=(fun y=>D.indicator g y*k (x-y)) by funext y;ring]
    exact steklov_indicator_pair D hD.measurableSet g _
  rw [he']
  exact hi.symm

#print axioms steklov_reflected_kernel_support
#print axioms steklov_local_mollify_derivative
end SharpSteklov
