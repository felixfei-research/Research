import CircleLog
import VirasoroPathLengths

open Real Set Function
open scoped ContDiff
noncomputable section
namespace VirasoroCircleLift
open VirasoroDistance (SmoothLift)

structure IntrinsicBaseLeg where
  T : ℝ
  hT : 0 < T
  f : ℝ → Circle → Circle
  g : ℝ → Circle → Circle
  U : ℝ × ℝ → ℝ
  V : ℝ × ℝ → ℝ
  W : ℝ × ℝ → ℝ
  Z : ℝ × ℝ → ℝ
  hU : ContDiff ℝ ∞ U
  hV : ContDiff ℝ ∞ V
  hW : ContDiff ℝ ∞ W
  hZ : ContDiff ℝ ∞ Z
  hUF : ∀ t ∈ Icc 0 T, ∀ x, U (t,x) = sphereRe f (t,x)
  hVF : ∀ t ∈ Icc 0 T, ∀ x, V (t,x) = sphereIm f (t,x)
  hWG : ∀ t ∈ Icc 0 T, ∀ x, W (t,x) = sphereRe g (t,x)
  hZG : ∀ t ∈ Icc 0 T, ∀ x, Z (t,x) = sphereIm g (t,x)
  hl : ∀ t ∈ Icc 0 T, LeftInverse (g t) (f t)
  hr : ∀ t ∈ Icc 0 T, RightInverse (g t) (f t)
  hp : ∀ t ∈ Icc 0 T, ∀ x, 0 < extSpeed U V (t,x)

structure LegLift (p : IntrinsicBaseLeg) where
  a : ℝ × ℝ → ℝ
  b : ℝ × ℝ → ℝ
  ha : ContDiff ℝ ∞ a
  hb : ContDiff ℝ ∞ b
  onLeg : ∀ t ∈ Icc 0 p.T,
      LeftInverse (fun x => b (t,x)) (fun x => a (t,x)) ∧
      RightInverse (fun x => b (t,x)) (fun x => a (t,x)) ∧
      (∀ x, a (t,x+turn)=a (t,x)+turn) ∧
      (∀ x, Circle.exp (a (t,x))=p.f t (Circle.exp x)) ∧
      (∀ x, Circle.exp (b (t,x))=p.g t (Circle.exp x)) ∧
      ∀ x, 0 < spacePartial a (t,x)

def IntrinsicBaseLeg.getLift (p : IntrinsicBaseLeg) : LegLift p := by
  let E := actual_circle_closed_leg_diffeo_lifts p.hT p.hU p.hV p.hW p.hZ
    p.hUF p.hVF p.hWG p.hZG p.hl p.hr p.hp
  exact ⟨E.choose,E.choose_spec.choose,E.choose_spec.choose_spec.1,
    E.choose_spec.choose_spec.2.1,E.choose_spec.choose_spec.2.2⟩

def LegLift.atTime {p : IntrinsicBaseLeg} (l : LegLift p) (t : ℝ) (ht : t ∈ Icc 0 p.T) :
    SmoothLift where
  f := fun x => l.a (t,x)
  inv := fun x => l.b (t,x)
  leftInv := (l.onLeg t ht).1
  rightInv := (l.onLeg t ht).2.1
  smooth := l.ha.comp (contDiff_const.prodMk contDiff_id)
  smoothInv := l.hb.comp (contDiff_const.prodMk contDiff_id)
  jacPos x := by
    rw [(spacePartial_hasDerivAt l.ha t x).deriv]
    exact (l.onLeg t ht).2.2.2.2.2 x
  equivariant := (l.onLeg t ht).2.2.1

theorem LegLift.project {p : IntrinsicBaseLeg} (l : LegLift p) (t : ℝ) (ht : t ∈ Icc 0 p.T) :
    projectedMap (l.atTime t ht) = p.f t := by
  funext z
  unfold projectedMap
  change Circle.exp (l.a (t,Complex.arg (z:ℂ))) = p.f t z
  rw [(l.onLeg t ht).2.2.2.1,Circle.exp_arg]

theorem LegLift.angleComponents {p : IntrinsicBaseLeg} (l : LegLift p)
    (t : ℝ) (ht : t ∈ Icc 0 p.T) (x : ℝ) :
    p.U (t,x) = cos (l.a (t,x)) ∧ p.V (t,x) = sin (l.a (t,x)) := by
  rw [p.hUF t ht,p.hVF t ht]
  unfold sphereRe sphereIm
  rw [← (l.onLeg t ht).2.2.2.1 x,cos_circle_exp,sin_circle_exp]
  exact ⟨rfl,rfl⟩

theorem LegLift.actual_jac {p : IntrinsicBaseLeg} (l : LegLift p) (t : ℝ)
    (ht : t ∈ Icc 0 p.T) (x : ℝ) :
    extSpeed p.U p.V (t,x) = deriv (l.atTime t ht).f x := by
  change extSpeed p.U p.V (t,x) = deriv (fun r => l.a (t,r)) x
  rw [(spacePartial_hasDerivAt l.ha t x).deriv]
  exact angular_space_from_extensions l.ha p.hU p.hV
    (fun y => (l.angleComponents t ht y).1) (fun y => (l.angleComponents t ht y).2) x

theorem LegLift.actual_time {p : IntrinsicBaseLeg} (l : LegLift p) (t : ℝ)
    (ht : t ∈ Icc 0 p.T) (x : ℝ) :
    extTimeSpeed p.U p.V (t,x) = timePartial l.a (t,x) :=
  angular_time_from_extensions l.ha p.hU p.hV p.hT
    (fun r hr y => (l.angleComponents r hr y).1)
    (fun r hr y => (l.angleComponents r hr y).2) t ht x

theorem LegLift.time_periodic {p : IntrinsicBaseLeg} (l : LegLift p) (t : ℝ)
    (ht : t ∈ Icc 0 p.T) : Periodic (fun x => timePartial l.a (t,x)) turn := by
  intro x
  have H := (timePartial_hasDerivAt l.ha t x).add_const turn
  have K := timePartial_hasDerivAt l.ha t (x+turn)
  have D := uniqueDiffOn_Icc p.hT t ht
  have H' := H.hasDerivWithinAt.congr (fun r hr => (l.onLeg r hr).2.2.1 x) ((l.onLeg t ht).2.2.1 x)
  exact (K.hasDerivWithinAt.derivWithin D).symm.trans (H'.derivWithin D)

def IntrinsicBaseLeg.euler (p : IntrinsicBaseLeg) (t x : ℝ) : ℂ :=
  (extTimeSpeed p.U p.V (t, Complex.arg (p.g t (Circle.exp x) : ℂ)) : ℝ)

theorem LegLift.actual_euler {p : IntrinsicBaseLeg} (l : LegLift p) (t : ℝ)
    (ht : t ∈ Icc 0 p.T) (x : ℝ) :
    p.euler t x = (timePartial l.a (t,l.b (t,x)) : ℂ) := by
  unfold IntrinsicBaseLeg.euler
  rw [l.actual_time t ht]
  obtain ⟨k,hk⟩ := Circle.exp_eq_exp.mp
    ((Circle.exp_arg (p.g t (Circle.exp x))).trans ((l.onLeg t ht).2.2.2.2.1 x).symm)
  have HH : Complex.arg (p.g t (Circle.exp x) : ℂ) = l.b (t,x)+k • turn := by
    simpa [zsmul_eq_mul] using hk
  rw [HH]
  exact congrArg Complex.ofReal ((l.time_periodic t ht).zsmul k (l.b (t,x)))

#print axioms LegLift.actual_euler
#print axioms LegLift.actual_jac
end VirasoroCircleLift
