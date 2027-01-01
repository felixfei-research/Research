import RobinClampedModeTrial
noncomputable section
open Set Filter Real
open scoped Topology NNReal
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1000000
theorem clamped_mode_eval {a b : ℝ} {k c g:ℝ→ℝ} {x y:ℝ}
    (hx:x∈Icc a b) (hy:y∈Icc (-1:ℝ) 1) :
    clampedModeTrial a b k c g (planeCart x y)=g x*cos (k x*(y-c x)):=by
  simp only [clampedModeTrial,planeCart_x,planeCart_y,mode_clamp_eq hx,mode_clamp_eq hy]
theorem clamped_mode_hasDeriv_x {a b : ℝ} {k c g:ℝ→ℝ} {x y K C G:ℝ}
    (hx:x∈Ioo a b) (hy:y∈Icc (-1:ℝ) 1)
    (hk:HasDerivAt k K x) (hc:HasDerivAt c C x) (hg:HasDerivAt g G x) :
    HasDerivAt (fun t=>clampedModeTrial a b k c g (planeCart t y))
      (G*cos (k x*(y-c x))-g x*sin (k x*(y-c x))*(K*(y-c x)-k x*C)) x := by
  have H:=hg.mul ((hk.mul (hc.const_sub y)).cos)
  have H' : HasDerivAt (fun t=>g t*cos (k t*(y-c t)))
      (G*cos (k x*(y-c x))-g x*sin (k x*(y-c x))*(K*(y-c x)-k x*C)) x := by
    convert H using 1 <;> simp only [Pi.mul_apply,Pi.neg_apply] <;> ring
  apply H'.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
  exact clamped_mode_eval (Ioo_subset_Icc_self ht) hy
theorem clamped_mode_hasDeriv_y {a b : ℝ} {k c g:ℝ→ℝ} {x y:ℝ}
    (hx:x∈Icc a b) (hy:y∈Ioo (-1:ℝ) 1) :
    HasDerivAt (fun t=>clampedModeTrial a b k c g (planeCart x t))
      (-g x*k x*sin (k x*(y-c x))) y := by
  have H:=(((hasDerivAt_id y).sub_const (c x)).const_mul (k x)).cos.const_mul (g x)
  have H':HasDerivAt (fun t=>g x*cos (k x*(t-c x))) (-g x*k x*sin (k x*(y-c x))) y:=by
    convert H using 1 <;> simp <;> ring
  apply H'.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hy.1 hy.2] with t ht
  exact clamped_mode_eval hx (Ioo_subset_Icc_self ht)
theorem clamped_mode_derivative_zero_x {a b : ℝ} {k c g:ℝ→ℝ} {x y:ℝ}
    (h:∀ᶠ t in 𝓝 x,g t=0) :
    HasDerivAt (fun t=>clampedModeTrial a b k c g (planeCart t y)) 0 x := by
  apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
  filter_upwards [h] with t ht
  simp [clampedModeTrial,planeCart_x,ht]
theorem clamped_mode_derivative_zero_y {a b : ℝ} {k c g:ℝ→ℝ} {x y:ℝ}
    (h:g x=0) :
    HasDerivAt (fun t=>clampedModeTrial a b k c g (planeCart x t)) 0 y := by
  have H : (fun t=>clampedModeTrial a b k c g (planeCart x t))=fun _=>0:=by funext t;simp [clampedModeTrial,planeCart_x,h]
  rw [H];exact hasDerivAt_const _ _
#print axioms clamped_mode_eval
#print axioms clamped_mode_hasDeriv_x
#print axioms clamped_mode_hasDeriv_y
#print axioms clamped_mode_derivative_zero_x
#print axioms clamped_mode_derivative_zero_y
end RobinFull
