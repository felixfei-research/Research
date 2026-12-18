import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
open Real MeasureTheory Set Filter Function
open scoped Topology
noncomputable section
namespace VirasoroCircleLift

def angularSpeed (u v : ℝ → ℝ) (x : ℝ) := u x*deriv v x-v x*deriv u x

def liftedAngle (u v : ℝ → ℝ) (a x : ℝ) :=
  a + ∫ y in (0:ℝ)..x, angularSpeed u v y

theorem angularSpeed_continuous {u v : ℝ → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
    Continuous (angularSpeed u v) :=
  (hu.continuous.mul (hv.continuous_deriv (by norm_num))).sub
    (hv.continuous.mul (hu.continuous_deriv (by norm_num)))

theorem liftedAngle_deriv {u v : ℝ → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (a x : ℝ) :
    HasDerivAt (liftedAngle u v a) (angularSpeed u v x) x := by
  have H := angularSpeed_continuous hu hv
  exact (intervalIntegral.integral_hasDerivAt_right (H.intervalIntegrable 0 x)
    H.aestronglyMeasurable.stronglyMeasurableAtFilter H.continuousAt).const_add a

theorem unit_tangent {u v : ℝ → ℝ} (hu : Differentiable ℝ u) (hv : Differentiable ℝ v)
    (hunit : ∀ x, u x^2 + v x^2 = 1) (x : ℝ) :
    deriv u x = -(angularSpeed u v x)*v x ∧ deriv v x = angularSpeed u v x*u x := by
  have H := (((hu x).hasDerivAt.pow 2).add ((hv x).hasDerivAt.pow 2))
  have hh : (fun y => u y^2+v y^2) = fun _ => (1:ℝ) := funext hunit
  have H' : HasDerivAt (fun y => u y^2+v y^2) 0 x := by rw [hh]; exact hasDerivAt_const _ _
  have HS := H.unique H'
  norm_num at HS
  have hz : u x*deriv u x+v x*deriv v x = 0 := by linarith
  unfold angularSpeed
  constructor
  · nlinarith only [hunit x, congrArg (fun y => y*deriv u x) (hunit x), mul_eq_zero_of_left hz (u x)]
  · nlinarith only [hunit x, congrArg (fun y => y*deriv v x) (hunit x), mul_eq_zero_of_left hz (v x)]

/-- An actual smooth unit-circle-valued curve has a global real angle built
from its angular derivative, with no covering-space or lift assumption. -/
theorem angle_lifts_unit_curve {u v : ℝ → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hunit : ∀ x, u x^2+v x^2=1) (a : ℝ) (hc : Real.cos a = u 0)
    (hs : Real.sin a = v 0) (x : ℝ) :
    Real.cos (liftedAngle u v a x) = u x ∧ Real.sin (liftedAngle u v a x) = v x := by
  let F := liftedAngle u v a
  let C := fun z => u z * Real.cos (F z) + v z * Real.sin (F z)
  let S := fun z => v z * Real.cos (F z) - u z * Real.sin (F z)
  have hdu := hu.differentiable (by norm_num)
  have hdv := hv.differentiable (by norm_num)
  have hC (z : ℝ) : HasDerivAt C 0 z := by
    have hF := liftedAngle_deriv hu hv a z
    have cc := (Real.hasDerivAt_cos (F z)).comp z hF
    have ss := (Real.hasDerivAt_sin (F z)).comp z hF
    have hh := ((hdu z).hasDerivAt.mul cc).add ((hdv z).hasDerivAt.mul ss)
    have ht := unit_tangent hdu hdv hunit z
    convert hh using 1
    rw [ht.1,ht.2]
    simp only [Function.comp_apply]
    ring
  have hS (z : ℝ) : HasDerivAt S 0 z := by
    have hF := liftedAngle_deriv hu hv a z
    have cc := (Real.hasDerivAt_cos (F z)).comp z hF
    have ss := (Real.hasDerivAt_sin (F z)).comp z hF
    have hh := ((hdv z).hasDerivAt.mul cc).sub ((hdu z).hasDerivAt.mul ss)
    have ht := unit_tangent hdu hdv hunit z
    convert hh using 1
    rw [ht.1,ht.2]
    simp only [Function.comp_apply]
    ring
  have hC0 : C 0 = 1 := by have H := hunit 0; simp [C,F,liftedAngle,hc,hs]; nlinarith
  have hS0 : S 0 = 0 := by simp [S,F,liftedAngle,hc,hs]; ring
  have hcx : C x = 1 := (is_const_of_deriv_eq_zero (fun z => (hC z).differentiableAt)
    (fun z => (hC z).deriv) x 0).trans hC0
  have hsx : S x = 0 := (is_const_of_deriv_eq_zero (fun z => (hS z).differentiableAt)
    (fun z => (hS z).deriv) x 0).trans hS0
  change u x * Real.cos (F x) + v x * Real.sin (F x) = 1 at hcx
  change v x * Real.cos (F x) - u x * Real.sin (F x) = 0 at hsx
  have hcs := Real.sin_sq_add_cos_sq (F x)
  change Real.cos (F x) = u x ∧ Real.sin (F x) = v x
  constructor
  · nlinarith only [congrArg (fun z => z*Real.cos (F x)) hcx,
      congrArg (fun z => z*Real.sin (F x)) hsx,congrArg (fun z => z*u x) hcs]
  · nlinarith only [congrArg (fun z => z*Real.sin (F x)) hcx,
      congrArg (fun z => z*Real.cos (F x)) hsx,congrArg (fun z => z*v x) hcs]

#print axioms angle_lifts_unit_curve
