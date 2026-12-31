import VBAutEstimate
open Set Function Filter MeasureTheory
open scoped BigOperators ENNReal Topology ContDiff
noncomputable section
namespace VirasoroFull
open VirasoroDistance

def vbDisp (f : SmoothLift) (x : ℝ) := f.f x-x
def vbIsoLift (f : SmoothLift) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) := vbMixLift SmoothLift.idLift f t ht
def vbIsoVelocity (f : SmoothLift) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (x : ℝ) :=
  vbDisp f ((vbIsoLift f t ht).inv x)

theorem vb_disp_smooth (f : SmoothLift) : ContDiff ℝ ∞ (vbDisp f) := f.smooth.sub contDiff_id

theorem vb_disp_periodic (f : SmoothLift) : Periodic (vbDisp f) turn := by
  intro x
  unfold vbDisp
  rw [f.equivariant]
  ring

theorem vb_iso_f (f : SmoothLift) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (x : ℝ) :
    (vbIsoLift f t ht).f x=x+t*vbDisp f x := by
  change vbMixFun SmoothLift.idLift f t x=_
  unfold vbMixFun vbDisp
  change (1-t)*x+t*f.f x=_
  ring

theorem vb_iso_jac (f : SmoothLift) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (x : ℝ) :
    deriv (vbIsoLift f t ht).f x=1+t*deriv (vbDisp f) x := by
  have he : (vbIsoLift f t ht).f=(fun x=>x+t*vbDisp f x) := funext (vb_iso_f f t ht)
  rw [he]
  exact ((hasDerivAt_id x).add (((vb_disp_smooth f).differentiable (by simp) x).hasDerivAt.const_mul t)).deriv

theorem vb_iso_velocity_smooth (f : SmoothLift) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    ContDiff ℝ ∞ (vbIsoVelocity f t ht) := (vb_disp_smooth f).comp (vbIsoLift f t ht).smoothInv

theorem vb_iso_velocity_periodic (f : SmoothLift) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    Periodic (vbIsoVelocity f t ht) turn := by
  intro x
  unfold vbIsoVelocity
  rw [VirasoroCritical.SmoothLift.inv_turn,vb_disp_periodic]

theorem vb_iso_velocity_pos (f : SmoothLift) (h : ∀ x,0<vbDisp f x) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (x : ℝ) :
    0<vbIsoVelocity f t ht x := h _

theorem vb_iso_velocity_deriv (f : SmoothLift) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (x : ℝ) :
    deriv (vbIsoVelocity f t ht) x=
    deriv (vbDisp f) ((vbIsoLift f t ht).inv x)/deriv (vbIsoLift f t ht).f ((vbIsoLift f t ht).inv x) := by
  unfold vbIsoVelocity
  have H := ((vb_disp_smooth f).differentiable (by simp) ((vbIsoLift f t ht).inv x)).hasDerivAt.comp x
    (((vbIsoLift f t ht).smoothInv.differentiable (by simp) x).hasDerivAt)
  rw [show deriv (fun x=>vbDisp f ((vbIsoLift f t ht).inv x)) x=_ from H.deriv,vb_inverse_deriv,div_eq_mul_inv]

theorem vb_iso_velocity_second (f : SmoothLift) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (x : ℝ) :
    deriv (deriv (vbIsoVelocity f t ht)) x=
    deriv (deriv (vbDisp f)) ((vbIsoLift f t ht).inv x)/(deriv (vbIsoLift f t ht).f ((vbIsoLift f t ht).inv x))^3 := by
  let g := vbIsoLift f t ht
  let D := vbDisp f
  let y := g.inv x
  have he : deriv (vbIsoVelocity f t ht)=(fun x=>deriv D (g.inv x)/(1+t*deriv D (g.inv x))) := by
    funext z
    rw [vb_iso_velocity_deriv,vb_iso_jac]
  rw [he]
  have hdp := ((contDiff_infty_iff_deriv.mp (vb_disp_smooth f)).2.differentiable (by simp) y).hasDerivAt.comp x
    ((g.smoothInv.differentiable (by simp) x).hasDerivAt)
  have hn : 1+t*deriv D y≠0 := by rw [←vb_iso_jac f t ht y]; exact (g.jacPos y).ne'
  have H := hdp.div ((hasDerivAt_const x (1:ℝ)).add (hdp.const_mul t)) hn
  have H' : HasDerivAt (fun x=>deriv D (g.inv x)/(1+t*deriv D (g.inv x)))
    ((deriv (deriv D) y*deriv g.inv x*(1+t*deriv D y)-deriv D y*(t*(deriv (deriv D) y*deriv g.inv x)))/(1+t*deriv D y)^2) x := by simpa [Function.comp_def,D,y] using H
  rw [H'.deriv,vb_inverse_deriv]
  change _ = deriv (deriv D) y/(deriv g.f y)^3
  have hj : deriv g.f y=1+t*deriv D y := vb_iso_jac f t ht y
  rw [hj]
  field_simp [hn]
  ring

#print axioms vb_iso_velocity_smooth
#print axioms vb_iso_velocity_deriv
#print axioms vb_iso_velocity_second
end VirasoroFull
