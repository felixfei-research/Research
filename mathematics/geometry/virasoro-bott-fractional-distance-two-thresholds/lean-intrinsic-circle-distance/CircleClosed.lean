import CirclePathSpace
open Real Set Function MeasureTheory
noncomputable section
namespace VirasoroCircleLift
theorem unit_tangent_on {u v : ℝ → ℝ} (hu : Differentiable ℝ u) (hv : Differentiable ℝ v)
    {T : ℝ} (hT : 0 < T) (hunit : ∀ x ∈ Icc 0 T, u x^2 + v x^2 = 1) {x : ℝ} (hx : x ∈ Icc 0 T) :
    deriv u x = -(angularSpeed u v x)*v x ∧ deriv v x = angularSpeed u v x*u x := by
  have H := (((hu x).hasDerivAt.pow 2).add ((hv x).hasDerivAt.pow 2))
  have huD : UniqueDiffWithinAt ℝ (Icc 0 T) x := (uniqueDiffOn_Icc hT) x hx
  have H' : HasDerivWithinAt (fun y => u y^2+v y^2) 0 (Icc 0 T) x :=
    (hasDerivWithinAt_const x (Icc 0 T) (1:ℝ)).congr (fun y hy => hunit y hy) (hunit x hx)
  have HS := (H.hasDerivWithinAt.derivWithin huD).symm.trans (H'.derivWithin huD)
  norm_num at HS
  have hz : u x*deriv u x+v x*deriv v x = 0 := by linarith
  unfold angularSpeed
  constructor
  · nlinarith only [hunit x hx, congrArg (fun y => y*deriv u x) (hunit x hx), mul_eq_zero_of_left hz (u x)]
  · nlinarith only [hunit x hx, congrArg (fun y => y*deriv v x) (hunit x hx), mul_eq_zero_of_left hz (v x)]

theorem angle_lifts_unit_closed_leg {u v : ℝ → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    {T : ℝ} (hT : 0 < T) (hunit : ∀ x ∈ Icc 0 T, u x^2+v x^2=1) (a : ℝ) (hc : Real.cos a = u 0)
    (hs : Real.sin a = v 0) {x : ℝ} (hx : x ∈ Icc 0 T) :
    Real.cos (liftedAngle u v a x) = u x ∧ Real.sin (liftedAngle u v a x) = v x := by
  let F := liftedAngle u v a
  let C := fun z => u z * Real.cos (F z) + v z * Real.sin (F z)
  let S := fun z => v z * Real.cos (F z) - u z * Real.sin (F z)
  have hdu := hu.differentiable (by norm_num)
  have hdv := hv.differentiable (by norm_num)
  have hC (z : ℝ) (hz : z ∈ Icc 0 T) : HasDerivAt C 0 z := by
    have hF := liftedAngle_deriv hu hv a z
    have cc := (Real.hasDerivAt_cos (F z)).comp z hF
    have ss := (Real.hasDerivAt_sin (F z)).comp z hF
    have hh := ((hdu z).hasDerivAt.mul cc).add ((hdv z).hasDerivAt.mul ss)
    have ht := unit_tangent_on hdu hdv hT hunit hz
    convert hh using 1
    rw [ht.1,ht.2]
    simp only [Function.comp_apply]
    ring
  have hS (z : ℝ) (hz : z ∈ Icc 0 T) : HasDerivAt S 0 z := by
    have hF := liftedAngle_deriv hu hv a z
    have cc := (Real.hasDerivAt_cos (F z)).comp z hF
    have ss := (Real.hasDerivAt_sin (F z)).comp z hF
    have hh := ((hdv z).hasDerivAt.mul cc).sub ((hdu z).hasDerivAt.mul ss)
    have ht := unit_tangent_on hdu hdv hT hunit hz
    convert hh using 1
    rw [ht.1,ht.2]
    simp only [Function.comp_apply]
    ring
  have hC0 : C 0 = 1 := by have H := hunit 0 ⟨le_rfl,hT.le⟩; simp [C,F,liftedAngle,hc,hs]; nlinarith
  have hS0 : S 0 = 0 := by simp [S,F,liftedAngle,hc,hs]; ring
  have con (F : ℝ → ℝ) (hd : ∀ z ∈ Icc 0 T, HasDerivAt F 0 z) : F x = F 0 := by
    have hcon : ContinuousOn F (Icc 0 T) := fun y hy => (hd y hy).continuousAt.continuousWithinAt
    exact constant_of_has_deriv_right_zero hcon
      (fun y hy => (hd y (mem_Icc_of_Ico hy)).hasDerivWithinAt) x hx
  have hcx : C x = 1 := (con C hC).trans hC0
  have hsx : S x = 0 := (con S hS).trans hS0
  change u x * Real.cos (F x) + v x * Real.sin (F x) = 1 at hcx
  change v x * Real.cos (F x) - u x * Real.sin (F x) = 0 at hsx
  have hcs := Real.sin_sq_add_cos_sq (F x)
  change Real.cos (F x) = u x ∧ Real.sin (F x) = v x
  constructor
  · nlinarith only [congrArg (fun z => z*Real.cos (F x)) hcx,
      congrArg (fun z => z*Real.sin (F x)) hsx,congrArg (fun z => z*u x) hcs]
  · nlinarith only [congrArg (fun z => z*Real.sin (F x)) hcx,
      congrArg (fun z => z*Real.cos (F x)) hsx,congrArg (fun z => z*v x) hcs]


#print axioms angle_lifts_unit_closed_leg
end VirasoroCircleLift
