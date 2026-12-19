import HardyCoreMoment
open Set MeasureTheory
namespace HardyShortTime

/-- Splitting the exact heat exponent on the complement of the centered
ball, retaining a genuine half-variance heat kernel for singular integrals. -/
theorem heat_exponent_split {r v t : ℝ} (hr : 0 ≤ r) (hv : r/2 ≤ v) (ht : 0 < t) :
    Real.exp (-v^2/(4*t)) ≤ Real.exp (-r^2/(32*t))*Real.exp (-v^2/(8*t)) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h : r^2 ≤ 4*v^2 := by
    nlinarith [mul_nonneg (show 0 ≤ 2*v-r by linarith) (show 0 ≤ 2*v+r by linarith)]
  have he : -v^2/(4*t) = (-8*v^2)/(32*t) := by ring
  have he' : -r^2/(32*t)+ -v^2/(8*t) = (-r^2-4*v^2)/(32*t) := by ring
  rw [he,he']
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith

/-- Uniform in time conversion of the half-density complement, including
the possible t⁻¹ singular expectation at the translated center. -/
theorem heat_tail_with_singular_moment {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (ht1 : t ≤ 1) :
    Real.exp (-r^2/(32*t)) * (1/r^2 + 1/t) ≤ 4096/r^4 := by
  let x := r^2/(32*t)
  have hx : 0 < x := by dsimp [x]; positivity
  have he : Real.exp (-x) ≤ 2/x^2 := by
    rw [Real.exp_neg, ← one_div]
    have hh := Real.sum_le_exp_of_nonneg hx.le 3
    norm_num [Finset.sum_range_succ] at hh
    exact (div_le_div_iff₀ (Real.exp_pos _) (by positivity)).mpr (by nlinarith)
  have he1 : Real.exp (-x) ≤ 1/x := by
    rw [Real.exp_neg, ← one_div]
    apply (div_le_div_iff₀ (Real.exp_pos _) hx).mpr
    linarith [Real.add_one_le_exp x]
  rw [neg_div]
  change Real.exp (-x) * (1/r^2 + 1/t) ≤ _
  rw [mul_add]
  have h1 : Real.exp (-x)*(1/r^2) ≤ 32*t/r^4 := by
    calc
      _ ≤ (1/x)*(1/r^2) := mul_le_mul_of_nonneg_right he1 (by positivity)
      _ = _ := by dsimp [x]; field_simp
  have h2 : Real.exp (-x)*(1/t) ≤ 2048*t/r^4 := by
    calc
      _ ≤ (2/x^2)*(1/t) := mul_le_mul_of_nonneg_right he (by positivity)
      _ = _ := by dsimp [x]; field_simp <;> ring
  have h3 : 32*t/r^4 + 2048*t/r^4 ≤ 4096/r^4 := by
    rw [← add_div]
    gcongr
    linarith
  exact (add_le_add h1 h2).trans h3
end HardyShortTime
