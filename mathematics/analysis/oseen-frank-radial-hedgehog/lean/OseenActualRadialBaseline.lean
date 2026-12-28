import OseenActualBaselineEnergy
open Real MeasureTheory Set Filter
noncomputable section
namespace OseenRecovery

theorem radialCartesian_diff (y:Vec3) (hy:radius y≠0) : DifferentiableAt ℝ radialCartesian y := by
  have hq : DifferentiableAt ℝ (fun z:Vec3=>vdot z z) y := by unfold vdot; fun_prop
  have hq0 : vdot y y≠0 := by intro h; apply hy; simp [radius,h]
  have hr := hq.sqrt hq0
  change DifferentiableAt ℝ radius y at hr
  apply differentiableAt_pi.mpr
  intro i
  have hh := (hasFDerivAt_apply i y).differentiableAt.mul (hr.fun_inv hy)
  simpa [radialCartesian,div_eq_mul_inv] using hh

theorem radialCartesianEntry (y:Vec3) (hy:radius y≠0) (i j:Fin 3) :
    linearMatrix (fderiv ℝ radialCartesian y) i j = (if i=j then 1 else 0)/radius y - y i*y j/(radius y)^3 := by
  let v:Vec3:=Pi.single j 1
  let path:=fun s:ℝ=>y+s • v
  have hp:HasDerivAt path v 0 := by
    convert (hasDerivAt_const (0:ℝ) y).add ((hasDerivAt_id 0).smul_const v) using 1
    simp
  have hp0:path 0=y := by simp [path]
  have hp' (k:Fin 3) : HasDerivAt (fun s=>path s k) (v k) 0 := hasDerivAt_pi.mp hp k
  have hq := (((hp' 0).mul (hp' 0)).add ((hp' 1).mul (hp' 1))).add ((hp' 2).mul (hp' 2))
  change HasDerivAt (fun s=>vdot (path s) (path s)) _ 0 at hq
  have hq0 : vdot (path 0) (path 0)≠0 := by rw [hp0]; intro h; apply hy; simp [radius,h]
  have hr := hq.sqrt hq0
  change HasDerivAt (fun s=>radius (path s)) _ 0 at hr
  have hh := (hp' i).div hr (show radius (path 0)≠0 by rwa [hp0])
  have hd := (radialCartesian_diff y hy).hasFDerivAt.comp_hasDerivAt_of_eq 0 hp hp0.symm
  have he := (hasDerivAt_pi.mp hd i).unique hh
  change linearMatrix (fderiv ℝ radialCartesian y) i j = _ at he
  rw [he,hp0]
  have hs : radius y ^ 2 = vdot y y := by unfold radius; exact Real.sq_sqrt (by unfold vdot; nlinarith only [sq_nonneg (y 0),sq_nonneg (y 1),sq_nonneg (y 2)])
  fin_cases j <;> fin_cases i <;> simp [v,Pi.single_apply, radius] at * <;> field_simp [hy] <;> nlinarith only [hs]

def radialGradient (y:Vec3) := linearMatrix (fderiv ℝ radialCartesian y)

theorem radialDivergence (y:Vec3) (hy:radius y≠0) : divcart (radialGradient y) = 2/radius y := by
  unfold divcart radialGradient
  rw [radialCartesianEntry y hy,radialCartesianEntry y hy,radialCartesianEntry y hy]
  simp only [if_true]
  have hs : radius y ^ 2 = vdot y y := by unfold radius; exact Real.sq_sqrt (by unfold vdot; nlinarith only [sq_nonneg (y 0),sq_nonneg (y 1),sq_nonneg (y 2)])
  unfold vdot at hs
  field_simp [hy]
  nlinarith only [hs]

theorem radialCurl (y:Vec3) (hy:radius y≠0) : curl3 (radialGradient y)=0 := by
  funext i
  fin_cases i <;> simp [curl3,radialGradient,radialCartesianEntry y hy] <;> ring

def actualRadialDensity (y:Vec3) : ℝ :=
  (divcart (radialGradient y))^2+8*vdot (cross3 (radialCartesian y) (curl3 (radialGradient y))) (cross3 (radialCartesian y) (curl3 (radialGradient y)))

theorem actualRadialDensity_eq (y:Vec3) (hy:radius y≠0) : actualRadialDensity y=radialPenalty y := by
  rw [actualRadialDensity,radialDivergence y hy,radialCurl y hy]
  simp [cross3,vdot,radialPenalty]; ring

#print axioms radialCartesianEntry
#print axioms actualRadialDensity_eq
end OseenRecovery
