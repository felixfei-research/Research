import RobinMollifierStrong

noncomputable section
open Set Metric MeasureTheory Filter ContinuousLinearMap Function
open scoped ENNReal Pointwise Topology NNReal ContDiff Convolution
namespace RobinFull
variable (dim : ℕ)
set_option maxHeartbeats 2000000

def RobinWeakPartial (D : Set (Point dim)) (f g : (Point dim)→ℝ) (i : Fin dim) : Prop :=
  ∀ φ : (Point dim)→ℝ,ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ⊆D →
    (∫ z in D,g z*φ z)=-(∫ z in D,f z*bulkPartial i φ z)

def robinReflectTranslate (x : (Point dim)) : (Point dim) ≃ₜ (Point dim) where
  toFun y:=x-y
  invFun y:=x-y
  left_inv y:=sub_sub_cancel x y
  right_inv y:=sub_sub_cancel x y
  continuous_toFun:=by fun_prop
  continuous_invFun:=by fun_prop

theorem robin_partial_reflected {k : (Point dim)→ℝ} (hk : ContDiff ℝ 1 k)
    (x y : (Point dim)) (i : Fin dim) :
    bulkPartial i (fun z=>k (x-z)) y = -bulkPartial i k (x-y) := by
  have h1 : HasFDerivAt (fun z:(Point dim)=>x-z) (-(ContinuousLinearMap.id ℝ (Point dim))) y := by
    simpa using (hasFDerivAt_const (𝕜:=ℝ) x y).sub (hasFDerivAt_id (𝕜:=ℝ) y)
  have h2 := ((hk.differentiable (by norm_num) (x-y)).hasFDerivAt.comp y h1).fderiv
  unfold bulkPartial
  rw [show fderiv ℝ (fun z=>k (x-z)) y=_ from h2]
  simp

theorem robin_reflected_kernel_support (ε : ℝ) (hε : 0<ε) (x : (Point dim)) :
    tsupport (fun y=>robinMollKernel dim ε hε (x-y))⊆closedBall x ε := by
  apply closure_minimal _ isClosed_closedBall
  intro y hy
  have H : x-y∈Function.support (robinMollKernel dim ε hε) := hy
  have hB := robin_moll_kernel_support dim ε hε H
  rw [mem_ball,dist_zero_right] at hB
  rw [mem_closedBall,dist_comm,dist_eq_norm]
  exact hB.le

theorem robin_mollify_convolution_swap (ε : ℝ) (hε : 0<ε) (f : (Point dim)→ℝ) :
    robinMollify dim ε hε f=f ⋆[lsmul ℝ ℝ,volume] robinMollKernel dim ε hε := by
  funext x
  rw [robin_mollify_reverse dim,convolution_def]
  apply integral_congr_ae
  exact ae_of_all _ fun y=>mul_comm _ _

theorem robin_indicator_pair (D : Set (Point dim)) (hD : MeasurableSet D) (f g : (Point dim)→ℝ) :
    (∫ z,D.indicator f z*g z)=∫ z in D,f z*g z := by
  have h : (fun z=>D.indicator f z*g z)=D.indicator (fun z=>f z*g z) := by
    funext z
    by_cases hz:z∈D <;> simp [hz]
  rw [h,integral_indicator hD]

theorem robin_local_mollify_derivative {D : Set (Point dim)} (hD : IsOpen D)
    {f g : (Point dim)→ℝ} (hf : MemLp f 2 (volume.restrict D)) (hg : MemLp g 2 (volume.restrict D))
    (i : Fin dim) (hw : RobinWeakPartial dim D f g i) (ε : ℝ) (hε : 0<ε) {x : (Point dim)}
    (hball : closedBall x ε⊆D) :
    bulkPartial i (robinMollify dim ε hε (D.indicator f)) x =
      robinMollify dim ε hε (D.indicator g) x := by
  let k:=robinMollKernel dim ε hε
  have hk : ContDiff ℝ 1 k := (robin_moll_kernel_smooth dim ε hε).of_le (by norm_num)
  have hks : HasCompactSupport k := robin_moll_kernel_compact dim ε hε
  have hφ : ContDiff ℝ 1 (fun z=>k (x-z)) := hk.comp (by fun_prop)
  have hφs : HasCompactSupport (fun z=>k (x-z)) := hks.comp_homeomorph (robinReflectTranslate dim x)
  have hφD : tsupport (fun z=>k (x-z))⊆D := (robin_reflected_kernel_support dim ε hε x).trans hball
  have hi := hw _ hφ hφs hφD
  simp_rw [robin_partial_reflected dim hk,mul_neg,integral_neg,neg_neg] at hi
  have hf0 : MemLp (D.indicator f) 2 volume := (memLp_indicator_iff_restrict hD.measurableSet).2 hf
  have hg0 : MemLp (D.indicator g) 2 volume := (memLp_indicator_iff_restrict hD.measurableSet).2 hg
  have hd := hks.hasFDerivAt_convolution_right (lsmul ℝ ℝ) (hf0.locallyIntegrable (by norm_num)) hk x
  unfold bulkPartial
  rw [robin_mollify_convolution_swap dim ε hε (D.indicator f),hd.fderiv,
    convolution_precompR_apply _ (hf0.locallyIntegrable (by norm_num)) (hks.fderiv ℝ)
      (hk.continuous_fderiv (by norm_num)) x (EuclideanSpace.single i (1:ℝ)),
    robin_mollify_reverse dim]
  simp only [convolution_def,lsmul_apply,smul_eq_mul]
  have he : (∫ t,(D.indicator f t)*fderiv ℝ k (x-t) (EuclideanSpace.single i (1:ℝ))) =
      ∫ t in D,f t*bulkPartial i k (x-t) := robin_indicator_pair dim D hD.measurableSet f _
  rw [he]
  have he' : (∫ y,k (x-y)*D.indicator g y)=∫ y in D,g y*k (x-y) := by
    rw [show (fun y=>k (x-y)*D.indicator g y)=(fun y=>D.indicator g y*k (x-y)) by funext y;ring]
    exact robin_indicator_pair dim D hD.measurableSet g _
  rw [he']
  exact hi.symm

#print axioms robin_reflected_kernel_support
#print axioms robin_local_mollify_derivative
end RobinFull
