import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace RobinGap

noncomputable def ratio (d a : ℝ) : ℝ :=
  (8 - 4*(2-Real.sqrt 2)*a)/(4-2*a^2)+(d-2)

private theorem sqrt_bound : Real.sqrt 2 < (3:ℝ)/2 := by
  have h : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hn := Real.sqrt_nonneg (2:ℝ)
  by_contra! hh
  nlinarith

private theorem denom_pos {a : ℝ} (h₀ : 0 ≤ a) (h₁ : a ≤ 1/10) :
    0 < 4-2*a^2 := by
  nlinarith [mul_nonneg h₀ (sub_nonneg.mpr h₁)]

private theorem difference (d a b : ℝ)
    (ha : 4-2*a^2 ≠ 0) (hb : 4-2*b^2 ≠ 0) :
    ratio d a - ratio d b =
      (b-a)*(16*(2-Real.sqrt 2)-16*(a+b)+8*(2-Real.sqrt 2)*a*b) /
      ((4-2*a^2)*(4-2*b^2)) := by
  unfold ratio
  field_simp
  ring

theorem ratio_strictAntiOn (d : ℝ) :
    StrictAntiOn (ratio d) (Set.Icc 0 (1/10)) := by
  intro a ha b hb hab
  have ha' := denom_pos ha.1 ha.2
  have hb' := denom_pos hb.1 hb.2
  have hs := sqrt_bound
  have hc : 0 ≤ 2-Real.sqrt 2 := by linarith
  have hprod : 0 ≤ 8*(2-Real.sqrt 2)*a*b := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc) ha.1) hb.1
  have hbr : 0 < 16*(2-Real.sqrt 2)-16*(a+b)+8*(2-Real.sqrt 2)*a*b := by
    linarith [ha.2,hb.2]
  apply sub_pos.mp
  rw [difference d a b ha'.ne' hb'.ne']
  exact div_pos (mul_pos (sub_pos.mpr hab) hbr) (mul_pos ha' hb')

theorem explicit_barrier_gap (d : ℝ) :
    1/100 < ratio d (1/40) - ratio d (3/40) := by
  rw [difference d (1/40) (3/40) (by norm_num) (by norm_num)]
  apply (lt_div_iff₀ (by norm_num)).mpr
  nlinarith [sqrt_bound]

#print axioms ratio_strictAntiOn
#print axioms explicit_barrier_gap
end RobinGap
