import RK10
import Mathlib.Analysis.Calculus.Deriv.Pow

namespace RK10
open scoped BigOperators
noncomputable section

theorem quarticMoment : (∑ i, b i * (c i)^4) = 77/384 := by
  have hi : (∑ i, w i * (((i.val % 5 : ℕ) : ℤ)^4)) = 1232 := by decide
  have hs (i : I) : b i * (c i)^4 = ((w i * (((i.val % 5 : ℕ) : ℤ)^4) : ℤ) : ℝ) / 6144 := by
    unfold b c
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    ring
  simp_rw [hs, ← Finset.sum_div, ← Int.cast_sum, hi]
  norm_num

def quarticField (t _ : ℝ) : ℝ := t^4
def quarticSolution (t : ℝ) : ℝ := t^5/5

theorem quarticSolution_initial : quarticSolution 0 = 0 := by norm_num [quarticSolution]
theorem quarticSolution_solves (t : ℝ) :
    HasDerivAt quarticSolution (quarticField t (quarticSolution t)) t := by
  unfold quarticSolution quarticField
  convert ((hasDerivAt_id t).pow 5).div_const (5:ℝ) using 1 <;> simp [id_eq] <;> ring

theorem quartic_actual_local_error (h : ℝ) :
    step 0 h (0:ℝ) quarticField - quarticSolution h = h^5/1920 := by
  unfold step quarticSolution
  simp only [zero_add, K, quarticField, smul_eq_mul, mul_pow]
  have hs : (∑ i, b i * ((c i)^4 * h^4)) = (77/384 : ℝ) * h^4 := by
    simp_rw [← mul_assoc, ← Finset.sum_mul, quarticMoment]
  rw [hs]
  ring

/-- On the smooth IVP y'=t^4, y(0)=0, the actual step is not locally order five. -/
theorem actual_order_five_obstruction :
    (∀ t, HasDerivAt quarticSolution (quarticField t (quarticSolution t)) t) ∧
    quarticSolution 0 = 0 ∧
    ¬ ∃ C δ : ℝ, 0 < δ ∧ ∀ h, 0 < h → h < δ →
      |step 0 h (0:ℝ) quarticField - quarticSolution h| ≤ C * h^6 := by
  refine ⟨quarticSolution_solves, quarticSolution_initial, ?_⟩
  rintro ⟨C, δ, hδ, hb⟩
  let e : ℝ := 3840*(|C|+1)
  have he : 0 < e := by dsimp [e]; positivity
  let h : ℝ := min (δ/2) (1/e)
  have hh : 0 < h := lt_min (by positivity) (div_pos zero_lt_one he)
  have hhd : h < δ := (min_le_left _ _).trans_lt (by linarith)
  have hhe : h * e ≤ 1 := (le_div_iff₀ he).mp (min_le_right _ _)
  have hk := hb h hh hhd
  rw [quartic_actual_local_error, abs_of_nonneg (by positivity)] at hk
  have hc : (1:ℝ)/1920 ≤ C*h := by
    apply le_of_mul_le_mul_left _ (pow_pos hh 5)
    convert hk using 1 <;> ring
  have hce := mul_le_mul_of_nonneg_right (le_abs_self C) hh.le
  have hs := mul_nonneg (show 0 ≤ (3840:ℝ) * h by positivity) hh.le
  dsimp [e] at hhe
  nlinarith [mul_le_mul_of_nonneg_left (hc.trans hce) (show 0 ≤ (3840:ℝ) by norm_num)]

#print axioms quarticSolution_solves
#print axioms quartic_actual_local_error
#print axioms actual_order_five_obstruction

end
end RK10
