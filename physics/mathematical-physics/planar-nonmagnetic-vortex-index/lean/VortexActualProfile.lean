import Mathlib.Tactic
import Mathlib.Data.Real.Sqrt

namespace Vortex
noncomputable section

def c0 (x : ℝ) : ℝ := 8*x+9-80/81
def c1 (x : ℝ) : ℝ := 28*x^2+30*x+10
def c2 (x : ℝ) : ℝ := 4*x^4+16*x^3+28*x^2+24*x+8
def discr (x : ℝ) : ℝ := 81*(4*c0 x*c2 x-(c1 x)^2)

theorem actual_discriminant_positive (x : ℝ) (hx : 0 ≤ x) : 0 < discr x := by
  by_cases h : x < 2
  · have h2 : 0 < 2-x := by linarith
    have eq : 32*discr x =
        117756*x^5+636*x^4*(2-x)+563848*x^3*(2-x)^2+
        468744*x^2*(2-x)^3+132220*x*(2-x)^4+12668*(2-x)^5 := by
      unfold discr c0 c1 c2
      ring
    have hp : 0 < 117756*x^5+636*x^4*(2-x)+563848*x^3*(2-x)^2+
        468744*x^2*(2-x)^3+132220*x*(2-x)^4+12668*(2-x)^5 := by positivity
    linarith
  · let w := x-2
    have hw : 0 ≤ w := by dsimp [w]; linarith
    have eq : discr x = 10368*w^5+92032*w^4+299568*w^3+
        434716*w^2+294072*w+117756 := by
      dsimp [w]
      unfold discr c0 c1 c2
      ring
    have hp : 0 < 10368*w^5+92032*w^4+299568*w^3+
        434716*w^2+294072*w+117756 := by positivity
    linarith

def residualPoly (x e z : ℝ) : ℝ :=
  (8*x+9-8*e) - c1 x*z + c2 x*z^2

/-- Strict positivity of the exact base-profile residual numerator. -/
theorem actual_base_residual_positive (x e z : ℝ) (hx : 0 ≤ x) (he : e ≤ 10/81) :
    0 < residualPoly x e z := by
  have hd := actual_discriminant_positive x hx
  have hc : 0 < c2 x := by unfold c2; positivity
  have hdisc : 0 < 4*c0 x*c2 x-(c1 x)^2 := by
    unfold discr at hd
    linarith
  have hs : 0 < (2*c2 x*z-c1 x)^2 + (4*c0 x*c2 x-(c1 x)^2) :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) hdisc
  have eq : 4*c2 x*(c0 x-c1 x*z+c2 x*z^2) =
      (2*c2 x*z-c1 x)^2+(4*c0 x*c2 x-(c1 x)^2) := by ring
  have ha : 0 < c0 x-c1 x*z+c2 x*z^2 := by
    by_contra hh
    have hn := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 4*c2 x) (le_of_not_gt hh)
    linarith
  unfold residualPoly c0 at *
  linarith

def radialLower (x e : ℝ) : ℝ := x^4/(x^3+e*(1+x))

/-- The radial defect of the original lower comparison is bounded by e/x². -/
theorem actual_profile_defect_bound (x e : ℝ) (hx : 0 < x) (he : 0 ≤ e) :
    x - radialLower x e ≤ e/x^2*(1+x) := by
  have hd : 0 < x^3+e*(1+x) := by positivity
  have hp : 0 < x^2 := by positivity
  unfold radialLower
  have heq : x - x^4/(x^3+e*(1+x)) = e*x*(1+x)/(x^3+e*(1+x)) := by
    field_simp [ne_of_gt hd]
    ring
  rw [heq]
  calc
    e*x*(1+x)/(x^3+e*(1+x)) ≤ e*x*(1+x)/(x^3) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      nlinarith [mul_nonneg he (show 0 ≤ 1+x by linarith)]
    _ = e/x^2*(1+x) := by
      field_simp [ne_of_gt hx]

/-- Monotonicity in the actual squared-radius variable. -/
theorem actual_radial_lower_monotone (x y e : ℝ) (hx : 0 < x) (hxy : x ≤ y) (he : 0 ≤ e) :
    radialLower x e ≤ radialLower y e := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have hdx : 0 < x^3+e*(1+x) := by positivity
  have hdy : 0 < y^3+e*(1+y) := by positivity
  unfold radialLower
  apply (div_le_div_iff₀ hdx hdy).mpr
  have eq : y^4*(x^3+e*(1+x))-x^4*(y^3+e*(1+y)) =
    (y-x)*(x^3*y^3+e*((x+y)*(x^2+y^2)+x*y*(x^2+x*y+y^2))) := by ring
  have hdiff : 0 ≤ y-x := sub_nonneg.mpr hxy
  have hn : 0 ≤ (y-x)*(x^3*y^3+e*((x+y)*(x^2+y^2)+x*y*(x^2+x*y+y^2))) := by positivity
  linarith

/-- Monotonicity in the inverse degree parameter e, in the required direction. -/
theorem actual_radial_lower_inverse_degree (x e f : ℝ) (hx : 0 < x)
    (he : 0 ≤ e) (hef : e ≤ f) : radialLower x f ≤ radialLower x e := by
  have hf : 0 ≤ f := le_trans he hef
  unfold radialLower
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  linarith [mul_le_mul_of_nonneg_right hef (show 0 ≤ 1+x by linarith)]

theorem actual_exterior_constants_180 :
    128/63 < radialLower ((7/4:ℝ)^2-1) (10/180^2) ∧
    ((7/4:ℝ)*(13/16))^2 < radialLower ((7/4:ℝ)^2-1) (10/180^2) ∧
    5/(((7/4:ℝ)^2-1)*(13/16)) < 3 := by
  norm_num [radialLower]

theorem actual_exterior_constants_9 :
    50/9 ≤ radialLower ((3:ℝ)^2-1) (10/9^2) ∧
    ((3:ℝ)*(25/28))^2 ≤ radialLower ((3:ℝ)^2-1) (10/9^2) := by
  norm_num [radialLower]

#print axioms Vortex.actual_discriminant_positive
#print axioms Vortex.actual_base_residual_positive
#print axioms Vortex.actual_profile_defect_bound
#print axioms Vortex.actual_radial_lower_monotone
#print axioms Vortex.actual_radial_lower_inverse_degree
#print axioms Vortex.actual_exterior_constants_180
#print axioms Vortex.actual_exterior_constants_9

end
end Vortex
