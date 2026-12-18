import CirclePathSpace
import VirasoroRightTranslation

open Real Function
noncomputable section
namespace VirasoroCircleLift
open VirasoroDistance (SmoothLift bottCocycle)

def projectedMap (a : SmoothLift) (z : Circle) : Circle :=
  Circle.exp (a.f (Complex.arg (z : ℂ)))

theorem projectedMap_exp (a : SmoothLift) (x : ℝ) :
    projectedMap a (Circle.exp x) = Circle.exp (a.f x) := by
  obtain ⟨k,hk⟩ := Circle.exp_eq_exp.mp (Circle.exp_arg (Circle.exp x))
  unfold projectedMap
  rw [hk,translate_lift_zsmul (a := a.f) a.equivariant]
  exact Circle.exp_eq_exp.mpr ⟨k,rfl⟩

theorem projectedMap_mul (a b : SmoothLift) :
    projectedMap (a.rightComp b) = projectedMap a ∘ projectedMap b := by
  funext z
  rw [← Circle.exp_arg z, Function.comp_apply,projectedMap_exp,projectedMap_exp,projectedMap_exp]
  rfl

theorem projectedMap_same_iff (a b : SmoothLift) :
    projectedMap a = projectedMap b ↔ ∃ k : ℤ, ∀ x, a.f x = b.f x+k*turn := by
  constructor
  · intro H
    apply unique_angle_up_to_deck a.smooth.continuous b.smooth.continuous _ 0
    intro x
    rw [← projectedMap_exp,← projectedMap_exp,H]
  · rintro ⟨k,hk⟩
    funext z
    exact Circle.exp_eq_exp.mpr ⟨k,hk _⟩

theorem ell_eq_of_projectedMap_eq {a b : SmoothLift} (H : projectedMap a = projectedMap b) :
    a.ell = b.ell := by
  obtain ⟨k,hk⟩ := (projectedMap_same_iff a b).mp H
  funext x
  have D := ((b.smooth.differentiable (by norm_num) x).hasDerivAt).add_const ((k:ℝ)*turn)
  have D' : HasDerivAt a.f (deriv b.f x) x := by
    rw [show a.f = fun y => b.f y+(k:ℝ)*turn from funext hk]
    exact D
  unfold SmoothLift.ell
  rw [D'.deriv]

theorem bott_eq_of_actual_circle_eq {a a' b b' : SmoothLift}
    (ha : projectedMap a = projectedMap a') (hb : projectedMap b = projectedMap b') :
    bottCocycle a b = bottCocycle a' b' := by
  have hA := ell_eq_of_projectedMap_eq ha
  have hB := ell_eq_of_projectedMap_eq hb
  obtain ⟨k,hk⟩ := (projectedMap_same_iff b b').mp hb
  unfold bottCocycle
  have H (x : ℝ) : a'.ell (b'.f x + k • turn) = a'.ell (b'.f x) :=
    (a'.ell_periodic.zsmul k) (b'.f x)
  simp only [hA,hB,hk,← zsmul_eq_mul,H]

#print axioms projectedMap_mul
#print axioms bott_eq_of_actual_circle_eq
end VirasoroCircleLift
