import CircleParametric
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
open Real MeasureTheory Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace VirasoroCircleLift

def sphereRe (f : ℝ → Circle → Circle) (p : ℝ × ℝ) : ℝ :=
  (f p.1 (Circle.exp p.2) : ℂ).re
def sphereIm (f : ℝ → Circle → Circle) (p : ℝ × ℝ) : ℝ :=
  (f p.1 (Circle.exp p.2) : ℂ).im

theorem sphere_half_norm (f : ℝ → Circle → Circle) (p : ℝ × ℝ) :
    sphereRe f p^2 + sphereIm f p^2 = 1 := by
  let z := f p.1 (Circle.exp p.2)
  have H := Complex.sq_norm (z : ℂ)
  rw [Complex.normSq_apply, Circle.norm_coe] at H
  change (z:ℂ).re^2 + (z:ℂ).im^2 = 1
  simpa [pow_two] using H.symm


def spacePartial (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) := fderiv ℝ F p (0,1)

theorem spacePartial_smooth {F : ℝ × ℝ → ℝ} (h : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (spacePartial F) :=
  (contDiff_infty_iff_fderiv.mp h).2.clm_apply contDiff_const

theorem spacePartial_hasDerivAt {F : ℝ × ℝ → ℝ} (h : ContDiff ℝ ∞ F) (t x : ℝ) :
    HasDerivAt (fun r => F (t,r)) (spacePartial F (t,x)) x := by
  have HX : HasDerivAt (fun r : ℝ => (t,r)) (0,1) x :=
    (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
  exact ((h.differentiable (by simp) (t,x)).hasFDerivAt.comp_hasDerivAt x HX)

def familySpeed (f : ℝ → Circle → Circle) (p : ℝ × ℝ) : ℝ :=
  sphereRe f p * spacePartial (sphereIm f) p - sphereIm f p * spacePartial (sphereRe f) p

theorem familySpeed_smooth {f : ℝ → Circle → Circle} (hRe : ContDiff ℝ ∞ (sphereRe f))
    (hIm : ContDiff ℝ ∞ (sphereIm f)) : ContDiff ℝ ∞ (familySpeed f) :=
  (hRe.mul (spacePartial_smooth hIm)).sub (hIm.mul (spacePartial_smooth hRe))

theorem familySpeed_eq {f : ℝ → Circle → Circle} (hRe : ContDiff ℝ ∞ (sphereRe f))
    (hIm : ContDiff ℝ ∞ (sphereIm f)) (t x : ℝ) :
    familySpeed f (t,x) =
      angularSpeed (fun r => sphereRe f (t,r)) (fun r => sphereIm f (t,r)) x := by
  rw [familySpeed,angularSpeed,(spacePartial_hasDerivAt hRe t x).deriv,
    (spacePartial_hasDerivAt hIm t x).deriv]

def baseAngle (f : ℝ → Circle → Circle) : ℝ → ℝ :=
  liftedAngle (fun t => sphereRe f (t,0)) (fun t => sphereIm f (t,0))
    (Complex.arg (f 0 (Circle.exp 0) : ℂ))

def familyAngle (f : ℝ → Circle → Circle) (p : ℝ × ℝ) : ℝ :=
  baseAngle f p.1 + ∫ x in (0:ℝ)..p.2, familySpeed f (p.1,x)

theorem cos_circle_exp (t : ℝ) : (Circle.exp t : ℂ).re = Real.cos t := by
  rw [Circle.coe_exp,Complex.exp_mul_I]
  simp only [← Complex.ofReal_cos,← Complex.ofReal_sin,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,mul_one,zero_mul,sub_zero,zero_add,add_zero]

theorem sin_circle_exp (t : ℝ) : (Circle.exp t : ℂ).im = Real.sin t := by
  rw [Circle.coe_exp,Complex.exp_mul_I]
  simp only [← Complex.ofReal_cos,← Complex.ofReal_sin,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,mul_one,zero_mul,sub_zero,zero_add,add_zero]

theorem baseAngle_lifts {f : ℝ → Circle → Circle} (hRe : ContDiff ℝ ∞ (sphereRe f))
    (hIm : ContDiff ℝ ∞ (sphereIm f)) (t : ℝ) :
    Circle.exp (baseAngle f t) = f t (Circle.exp 0) := by
  let a := Complex.arg (f 0 (Circle.exp 0) : ℂ)
  have ha : Circle.exp a = f 0 (Circle.exp 0) := Circle.exp_arg _
  have hc : Real.cos a = sphereRe f (0,0) := by rw [← cos_circle_exp,ha]; rfl
  have hs : Real.sin a = sphereIm f (0,0) := by rw [← sin_circle_exp,ha]; rfl
  have hh := angle_lifts_unit_curve (hRe.comp (contDiff_id.prodMk contDiff_const))
    (hIm.comp (contDiff_id.prodMk contDiff_const)) (fun r => sphere_half_norm f (r,0))
    a hc hs t
  apply Subtype.ext
  exact Complex.ext (by rw [cos_circle_exp]; exact hh.1) (by rw [sin_circle_exp]; exact hh.2)

theorem familyAngle_lifts {f : ℝ → Circle → Circle} (hRe : ContDiff ℝ ∞ (sphereRe f))
    (hIm : ContDiff ℝ ∞ (sphereIm f)) (t x : ℝ) :
    Circle.exp (familyAngle f (t,x)) = f t (Circle.exp x) := by
  have hc : Real.cos (baseAngle f t) = sphereRe f (t,0) := by
    rw [← cos_circle_exp,baseAngle_lifts hRe hIm]; rfl
  have hs : Real.sin (baseAngle f t) = sphereIm f (t,0) := by
    rw [← sin_circle_exp,baseAngle_lifts hRe hIm]; rfl
  have hh := angle_lifts_unit_curve (hRe.comp (contDiff_const.prodMk contDiff_id))
    (hIm.comp (contDiff_const.prodMk contDiff_id)) (fun r => sphere_half_norm f (t,r))
    (baseAngle f t) hc hs x
  have he : familyAngle f (t,x) =
      liftedAngle (fun r => sphereRe f (t,r)) (fun r => sphereIm f (t,r)) (baseAngle f t) x := by
    unfold familyAngle liftedAngle
    simp_rw [familySpeed_eq hRe hIm]
  rw [he]
  apply Subtype.ext
  exact Complex.ext (by rw [cos_circle_exp]; exact hh.1) (by rw [sin_circle_exp]; exact hh.2)

theorem baseAngle_smooth {f : ℝ → Circle → Circle} (hRe : ContDiff ℝ ∞ (sphereRe f))
    (hIm : ContDiff ℝ ∞ (sphereIm f)) : ContDiff ℝ ∞ (baseAngle f) := by
  have hx : ContDiff ℝ ∞ (fun t => sphereRe f (t,0)) :=
    hRe.comp (contDiff_id.prodMk contDiff_const)
  have hy : ContDiff ℝ ∞ (fun t => sphereIm f (t,0)) :=
    hIm.comp (contDiff_id.prodMk contDiff_const)
  have hd : ContDiff ℝ ∞ (angularSpeed (fun t => sphereRe f (t,0)) (fun t => sphereIm f (t,0))) :=
    (hx.mul (contDiff_infty_iff_deriv.mp hy).2).sub
      (hy.mul (contDiff_infty_iff_deriv.mp hx).2)
  let a := Complex.arg (f 0 (Circle.exp 0) : ℂ)
  let S := angularSpeed (fun t => sphereRe f (t,0)) (fun t => sphereIm f (t,0))
  have HH := (variableIntegral_smooth (hd.comp contDiff_snd)).comp
    (contDiff_const.prodMk (contDiff_id : ContDiff ℝ ∞ (id : ℝ → ℝ)) : ContDiff ℝ ∞ (fun t : ℝ => ((0:ℝ),t)))
  exact contDiff_const.add HH

theorem familyAngle_smooth {f : ℝ → Circle → Circle} (hRe : ContDiff ℝ ∞ (sphereRe f))
    (hIm : ContDiff ℝ ∞ (sphereIm f)) : ContDiff ℝ ∞ (familyAngle f) :=
  ((baseAngle_smooth hRe hIm).comp contDiff_fst).add (variableIntegral_smooth (familySpeed_smooth hRe hIm))

#print axioms familyAngle_lifts
#print axioms familyAngle_smooth
