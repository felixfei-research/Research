import GibbsDLRSingleton
open scoped BigOperators
open Function Set Filter MeasureTheory
namespace GibbsFit.Binary

noncomputable def mismatchField (a : ℕ→ℝ) (z : ℤ) (x y : Configuration) (r : ℕ) : ℝ :=
  (if x (z+r) ≠ y (z+r) then |a r| else 0) +
  (if x (z-r) ≠ y (z-r) then |a r| else 0)

theorem mismatchField_nonneg (a : ℕ→ℝ) (z : ℤ) (x y : Configuration) (r : ℕ) :
    0≤mismatchField a z x y r := by
  unfold mismatchField
  exact add_nonneg (by split; exact abs_nonneg _; exact le_rfl)
    (by split; exact abs_nonneg _; exact le_rfl)

theorem mismatchField_summable (a : ℕ→ℝ) (ha : Summable (fun r => |a r|))
    (z : ℤ) (x y : Configuration) : Summable (mismatchField a z x y) := by
  refine Summable.of_nonneg_of_le (mismatchField_nonneg a z x y) (fun r=>?_) (ha.mul_left 2)
  unfold mismatchField
  rw [two_mul]
  split <;> split <;> linarith [abs_nonneg (a r)]

theorem generalPairFieldTerm_summable (a : ℕ→ℝ) (ha : Summable (fun r => |a r|))
    (z : ℤ) (x : Configuration) : Summable (fun r=>generalPairFieldTerm a z r x) :=
  Summable.of_norm_bounded (ha.mul_left 4) (fun r => generalPairFieldTerm_norm a z r x)

theorem infinite_kernel_change_coeff (a b : ℕ→ℝ)
    (ha : Summable (fun r=>|a r|)) (hb : Summable (fun r=>|b r|)) (z : ℤ) (x : Configuration) :
    |generalPairKernel a z x-generalPairKernel b z x| ≤ ∑' r, |a r-b r| := by
  have hab : Summable (fun r=>|a r-b r|) := Summable.of_nonneg_of_le (fun _=>abs_nonneg _)
    (fun r => abs_sub _ _) (ha.add hb)
  have hdom (r : ℕ) : ‖generalPairFieldTerm a z r x-generalPairFieldTerm b z r x‖≤4*|a r-b r| := by
    rw [show generalPairFieldTerm a z r x-generalPairFieldTerm b z r x =
      generalPairFieldTerm (fun r=>a r-b r) z r x by unfold generalPairFieldTerm; dsimp only; ring]
    exact generalPairFieldTerm_norm _ _ _ _
  unfold generalPairKernel
  refine (logistic_diff_le _ _).trans ?_
  rw [← (generalPairFieldTerm_summable a ha z x).tsum_sub (generalPairFieldTerm_summable b hb z x)]
  have hi : |∑' r, (generalPairFieldTerm a z r x-generalPairFieldTerm b z r x)| ≤
      4*∑' r, |a r-b r| := by
    rw [← Real.norm_eq_abs,← tsum_mul_left]
    have hn := Summable.of_nonneg_of_le (fun _=>norm_nonneg _) hdom (hab.mul_left 4)
    exact (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum hdom (hab.mul_left 4))
  exact ((mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ)≤1/4))).trans_eq (by ring)

theorem infinite_kernel_word_influence (a : ℕ→ℝ) (ha : Summable (fun r=>|a r|))
    (z : ℤ) (x y : Configuration) :
    |generalPairKernel a z x-generalPairKernel a z y| ≤ ∑' r, mismatchField a z x y r := by
  have hdom (r : ℕ) : ‖generalPairFieldTerm a z r x-generalPairFieldTerm a z r y‖≤
      4*mismatchField a z x y r := by
    let ds := GibbsFlip.spin (x (z+r))-GibbsFlip.spin (y (z+r))
    let dt := GibbsFlip.spin (x (z-r))-GibbsFlip.spin (y (z-r))
    rw [show generalPairFieldTerm a z r x-generalPairFieldTerm a z r y = 2*a r*(ds+dt) by
      unfold generalPairFieldTerm; dsimp only [ds,dt]; ring]
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    refine (mul_le_mul_of_nonneg_left (abs_add_le ds dt) (by positivity)).trans_eq ?_
    dsimp only [ds,dt]
    rw [spin_difference_exact,spin_difference_exact]
    unfold mismatchField
    split <;> split <;> ring
  unfold generalPairKernel
  refine (logistic_diff_le _ _).trans ?_
  rw [← (generalPairFieldTerm_summable a ha z x).tsum_sub (generalPairFieldTerm_summable a ha z y)]
  have hi : |∑' r, (generalPairFieldTerm a z r x-generalPairFieldTerm a z r y)| ≤
      4*∑' r, mismatchField a z x y r := by
    rw [← Real.norm_eq_abs,← tsum_mul_left]
    have hu := (mismatchField_summable a ha z x y).mul_left 4
    have hn := Summable.of_nonneg_of_le (fun _=>norm_nonneg _) hdom hu
    exact (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum hdom hu)
  exact ((mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ)≤1/4))).trans_eq (by ring)

theorem actual_infinite_pair_kernel_comparison (a b : ℕ→ℝ)
    (ha : Summable (fun r=>|a r|)) (hb : Summable (fun r=>|b r|)) (z : ℤ) (x y : Configuration) :
    |generalPairKernel a z x-generalPairKernel b z y| ≤
      (∑' r, |a r-b r|) + ∑' r, mismatchField a z x y r := by
  simpa only [add_comm (∑' r, |a r-b r|),sub_add_sub_cancel] using
    (abs_add_le (generalPairKernel a z x-generalPairKernel a z y)
      (generalPairKernel a z y-generalPairKernel b z y)).trans
        (add_le_add (infinite_kernel_word_influence a ha z x y)
          (infinite_kernel_change_coeff a b ha hb z y))
#print axioms actual_infinite_pair_kernel_comparison
end GibbsFit.Binary

