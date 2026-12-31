import SemidiskGeneralRadialY
noncomputable section
open Set Filter MeasureTheory Metric SemidiskModel
open scoped NNReal ENNReal Topology ContDiff
namespace SemidiskPhysical

theorem radialY_lap {f:ℝ→ℝ} (hf:ContDiff ℝ ∞ f)
    (hS:ContDiff ℝ ∞ (radialY f)) {x y:ℝ} (hr:0<radius (x,y)) :
    planarLaplacian (radialY f) (x,y)=
      y*(deriv (deriv f) (radius (x,y))+3/radius (x,y)*deriv f (radius (x,y))) := by
  let r:=radius (x,y)
  have hr0:r≠0:=hr.ne'
  have h1:ContDiff ℝ ∞ (deriv f):=contDiff_infty_iff_deriv.mp hf |>.2
  have hR:Continuous radius:=by unfold radius;fun_prop
  have hX:∀ᶠ t in 𝓝 x,0<radius (t,y):=(isOpen_lt continuous_const (hR.comp (continuous_id.prodMk continuous_const))).mem_nhds hr
  have hY:∀ᶠ t in 𝓝 y,0<radius (x,t):=(isOpen_lt continuous_const (hR.comp (continuous_const.prodMk continuous_id))).mem_nhds hr
  have hDX:(fun t=>dx (radialY f) (t,y))=ᶠ[𝓝 x](fun t=>y*deriv f (radius (t,y))*rPartialX t y):=by
    filter_upwards [hX] with t ht
    exact (dx_hasDerivAt (hS.differentiable (by simp) _)).unique (radialY_X hf ht)
  have hDY:(fun t=>dy (radialY f) (x,t))=ᶠ[𝓝 y](fun t=>f (radius (x,t))+t*deriv f (radius (x,t))*rPartialY x t):=by
    filter_upwards [hY] with t ht
    exact (dy_hasDerivAt (hS.differentiable (by simp) _)).unique (radialY_Y hf ht)
  have hXX:HasDerivAt (fun t=>dx (radialY f) (t,y))
      (y*(deriv (deriv f) r*(x/r)^2+deriv f r*(1/r-x^2/r^3))) x:=by
    have H:=(((h1.differentiable (by simp) _).hasDerivAt.comp x (radius_hasDerivX hr)).const_mul y).mul
      ((hasDerivAt_id x).div (radius_hasDerivX hr) hr0)
    refine HasDerivAt.congr_of_eventuallyEq ?_ hDX
    convert H using 1
    · dsimp [r,rPartialX]
      field_simp
      <;> ring
  have hYY:HasDerivAt (fun t=>dy (radialY f) (x,t))
      (2*deriv f r*(y/r)+y*(deriv (deriv f) r*(y/r)^2+deriv f r*(1/r-y^2/r^3))) y:=by
    have H:=((hf.differentiable (by simp) _).hasDerivAt.comp y (radius_hasDerivY hr)).add
      (((hasDerivAt_id y).mul ((h1.differentiable (by simp) _).hasDerivAt.comp y (radius_hasDerivY hr))).mul
        ((hasDerivAt_id y).div (radius_hasDerivY hr) hr0))
    refine HasDerivAt.congr_of_eventuallyEq ?_ hDY
    convert H using 1
    · dsimp [r,rPartialY]
      field_simp
      <;> ring
  have hxx:dx (dx (radialY f)) (x,y)=_ :=
    (dx_hasDerivAt ((contDiff_partial hS 0).differentiable (by simp) _)).unique hXX
  have hyy:dy (dy (radialY f)) (x,y)=_ :=
    (dy_hasDerivAt ((contDiff_partial hS 1).differentiable (by simp) _)).unique hYY
  rw [planarLaplacian,Fin.sum_univ_two]
  change dx (dx (radialY f)) (x,y)+dy (dy (radialY f)) (x,y)=_
  rw [hxx,hyy]
  have hR2:r^2=x^2+y^2:=Real.sq_sqrt (by positivity)
  change _=y*(deriv (deriv f) r+3/r*deriv f r)
  field_simp [hr0]
  linear_combination (y*deriv f r-y*deriv (deriv f) r*r)*hR2

#print axioms radialY_lap
end SemidiskPhysical
