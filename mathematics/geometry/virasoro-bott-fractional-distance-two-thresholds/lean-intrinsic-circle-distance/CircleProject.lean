import CircleCentral
import CircleInverseExtension

open Real Set Function MeasureTheory
open scoped ContDiff ENNReal Topology
noncomputable section
namespace VirasoroCircleLift
open VirasoroDistance (SmoothLift BaseLeg CentralLeg)

def circleOfLift (a : ℝ → ℝ) (z : Circle) : Circle := Circle.exp (a (Complex.arg (z:ℂ)))

theorem circleOfLift_exp (a : ℝ → ℝ) (ha : ∀ x, a (x+turn)=a x+turn) (x : ℝ) :
    circleOfLift a (Circle.exp x) = Circle.exp (a x) := by
  obtain ⟨k,hk⟩ := Circle.exp_eq_exp.mp (Circle.exp_arg (Circle.exp x))
  unfold circleOfLift
  rw [hk,translate_lift_zsmul ha]
  exact Circle.exp_eq_exp.mpr ⟨k,rfl⟩

theorem lift_inv_equivariant (a : SmoothLift) (x : ℝ) :
    a.inv (x+turn)=a.inv x+turn := by
  apply a.leftInv.injective
  have H : a.f (a.inv (x+turn)) = x+turn := a.rightInv _
  have K : a.f (a.inv x) = x := a.rightInv _
  rw [H,a.equivariant,K]

structure ProjectedLeg (p : BaseLeg) where
  q : IntrinsicBaseLeg
  l : LegLift q
  duration : q.T = p.duration
  projected : ∀ t, q.f t = projectedMap (p.lift t)
  same : ∀ t (ht : t ∈ Icc 0 q.T), l.atTime t ht = p.lift t

def toProjectedLeg {p : BaseLeg} (hp : p.JointSmooth) : ProjectedLeg p := by
  let A := hp.liftExt.choose
  have hA := hp.liftExt.choose_spec.1
  have hAF (t : ℝ) (ht : t ∈ Icc 0 p.duration) (x : ℝ) :
      A (t,x) = (p.lift t).f x := hp.liftExt.choose_spec.2 ⟨ht,mem_univ x⟩
  have hL (t : ℝ) (ht : t ∈ Icc 0 p.duration) :
      LeftInverse ((p.lift t).inv) (fun x => A (t,x)) := by
    intro x
    change (p.lift t).inv (A (t,x)) = x
    rw [hAF t ht]; exact (p.lift t).leftInv x
  have hR (t : ℝ) (ht : t ∈ Icc 0 p.duration) :
      RightInverse ((p.lift t).inv) (fun x => A (t,x)) := by
    intro x
    change A (t,(p.lift t).inv x) = x
    rw [hAF t ht]; exact (p.lift t).rightInv x
  have hAD (t : ℝ) (ht : t ∈ Icc 0 p.duration) (x : ℝ) :
      0 < spacePartial A (t,x) := by
    rw [← (spacePartial_hasDerivAt hA t x).deriv,funext (hAF t ht)]
    exact (p.lift t).jacPos x
  let E := smooth_parameter_inverse_extension (B := fun q => (p.lift q.1).inv q.2) isClosed_Icc
    ⟨0,⟨le_rfl,p.duration_pos.le⟩⟩ hA hL hR (fun t ht x => (hAD t ht x).ne')
  let B := E.choose
  have hB := E.choose_spec.1
  have hBI (t : ℝ) (ht : t ∈ Icc 0 p.duration) (x : ℝ) : B (t,x) = (p.lift t).inv x :=
    E.choose_spec.2 t ht x
  let f := fun t => projectedMap (p.lift t)
  let g := fun t => circleOfLift (p.lift t).inv
  have hf (t : ℝ) (ht : t ∈ Icc 0 p.duration) (x : ℝ) :
      Circle.exp (A (t,x)) = f t (Circle.exp x) := by
    rw [hAF _ ht]
    exact (projectedMap_exp _ _).symm
  have hg (t : ℝ) (ht : t ∈ Icc 0 p.duration) (x : ℝ) :
      Circle.exp (B (t,x)) = g t (Circle.exp x) := by
    rw [hBI _ ht]
    exact (circleOfLift_exp _ (lift_inv_equivariant _) x).symm
  have hF (t : ℝ) (ht : t ∈ Icc 0 p.duration) : LeftInverse (g t) (f t) := by
    intro z
    rw [← Circle.exp_arg z, ← hf _ ht, ← hg _ ht, hAF _ ht,hBI _ ht]
    exact congrArg Circle.exp ((p.lift t).leftInv _)
  have hG (t : ℝ) (ht : t ∈ Icc 0 p.duration) : RightInverse (g t) (f t) := by
    intro z
    rw [← Circle.exp_arg z, ← hg _ ht, ← hf _ ht, hBI _ ht,hAF _ ht]
    exact congrArg Circle.exp ((p.lift t).rightInv _)
  let U : P → ℝ := fun x => cos (A x)
  let V : P → ℝ := fun x => sin (A x)
  have hU : ContDiff ℝ ∞ U := contDiff_cos.comp hA
  have hV : ContDiff ℝ ∞ V := contDiff_sin.comp hA
  let q : IntrinsicBaseLeg := {
    T := p.duration, hT := p.duration_pos, f := f, g := g, U := U, V := V,
    W := fun x => cos (B x), Z := fun x => sin (B x), hU := hU, hV := hV,
    hW := contDiff_cos.comp hB, hZ := contDiff_sin.comp hB,
    hUF := fun t ht x => by unfold U sphereRe; rw [← hf _ ht,cos_circle_exp],
    hVF := fun t ht x => by unfold V sphereIm; rw [← hf _ ht,sin_circle_exp],
    hWG := fun t ht x => by unfold sphereRe; rw [← hg _ ht,cos_circle_exp],
    hZG := fun t ht x => by unfold sphereIm; rw [← hg _ ht,sin_circle_exp],
    hl := hF, hr := hG,
    hp := fun t ht x => by
      rw [angular_space_from_extensions hA hU hV (fun _ => rfl) (fun _ => rfl)]
      exact hAD _ ht _ }
  let l : LegLift q := ⟨A,B,hA,hB,fun t ht => ⟨
    fun x => by change B (t,A (t,x)) = x; rw [hBI _ ht]; exact hL _ ht x,
    fun x => by change A (t,B (t,x)) = x; rw [hBI _ ht]; exact hR _ ht x,
    fun x => by rw [hAF _ ht,hAF _ ht,(p.lift t).equivariant],
    hf _ ht,hg _ ht,hAD _ ht⟩⟩
  exact ⟨q,l,rfl,fun _ => rfl,fun t ht => SmoothLift.ext_f (funext (hAF t ht))⟩

#print axioms toProjectedLeg
end VirasoroCircleLift
