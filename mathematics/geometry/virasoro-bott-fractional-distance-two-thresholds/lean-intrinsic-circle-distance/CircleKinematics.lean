import CircleClosedInverse
import CircleBott

open Real Set Function
open scoped ContDiff
noncomputable section
namespace VirasoroCircleLift

def timePartial (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) := fderiv ℝ F p (1,0)

theorem timePartial_smooth {F : ℝ × ℝ → ℝ} (h : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (timePartial F) :=
  (contDiff_infty_iff_fderiv.mp h).2.clm_apply contDiff_const

theorem timePartial_hasDerivAt {F : ℝ × ℝ → ℝ} (h : ContDiff ℝ ∞ F) (t x : ℝ) :
    HasDerivAt (fun r => F (r,x)) (timePartial F (t,x)) t := by
  have HX : HasDerivAt (fun r : ℝ => (r,x)) (1,0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact ((h.differentiable (by simp) (t,x)).hasFDerivAt.comp_hasDerivAt t HX)

def extTimeSpeed (U V : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :=
  U p * timePartial V p - V p * timePartial U p

theorem angular_time_from_extensions
    {A U V : ℝ × ℝ → ℝ} (hA : ContDiff ℝ ∞ A)
    (hU : ContDiff ℝ ∞ U) (hV : ContDiff ℝ ∞ V) {T : ℝ} (hT : 0<T)
    (hRe : ∀ t ∈ Icc 0 T, ∀ x, U (t,x) = cos (A (t,x)))
    (hIm : ∀ t ∈ Icc 0 T, ∀ x, V (t,x) = sin (A (t,x)))
    (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) :
    extTimeSpeed U V (t,x) = timePartial A (t,x) := by
  have uD := timePartial_hasDerivAt hU t x
  have vD := timePartial_hasDerivAt hV t x
  have aD := timePartial_hasDerivAt hA t x
  have huniq := uniqueDiffOn_Icc hT t ht
  have hdu := aD.cos.hasDerivWithinAt.congr
    (fun y hy => hRe y hy x) (hRe t ht x)
  have hdv := aD.sin.hasDerivWithinAt.congr
    (fun y hy => hIm y hy x) (hIm t ht x)
  have hr := (uD.hasDerivWithinAt.derivWithin huniq).symm.trans (hdu.derivWithin huniq)
  have hi := (vD.hasDerivWithinAt.derivWithin huniq).symm.trans (hdv.derivWithin huniq)
  unfold extTimeSpeed
  rw [hRe t ht, hIm t ht, hr, hi]
  ring_nf
  nlinarith only [congrArg (fun q : ℝ => q * timePartial A (t,x)) (cos_sq_add_sin_sq (A (t,x)))]

theorem angular_space_from_extensions
    {A U V : ℝ × ℝ → ℝ} (hA : ContDiff ℝ ∞ A)
    (hU : ContDiff ℝ ∞ U) (hV : ContDiff ℝ ∞ V)
    {t : ℝ}
    (hRe : ∀ x, U (t,x) = cos (A (t,x)))
    (hIm : ∀ x, V (t,x) = sin (A (t,x))) (x : ℝ) :
    extSpeed U V (t,x) = spacePartial A (t,x) := by
  have uD := spacePartial_hasDerivAt hU t x
  have vD := spacePartial_hasDerivAt hV t x
  have aD := spacePartial_hasDerivAt hA t x
  have hdu : HasDerivAt (fun r => U (t,r)) _ x := (funext hRe).symm ▸ aD.cos
  have hdv : HasDerivAt (fun r => V (t,r)) _ x := (funext hIm).symm ▸ aD.sin
  have hr := uD.deriv.symm.trans hdu.deriv
  have hi := vD.deriv.symm.trans hdv.deriv
  unfold extSpeed
  rw [hRe, hIm, hr, hi]
  ring_nf
  nlinarith only [congrArg (fun q : ℝ => q * spacePartial A (t,x)) (cos_sq_add_sin_sq (A (t,x)))]

#print axioms angular_time_from_extensions
#print axioms angular_space_from_extensions
end VirasoroCircleLift
