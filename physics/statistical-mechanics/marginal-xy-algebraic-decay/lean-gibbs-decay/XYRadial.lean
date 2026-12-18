import XYRotationCost
open Set
noncomputable section
namespace MarginalXY

lemma radialStep_bounded (i : ℕ) (r : ℝ) : 0 ≤ radialStep i r ∧ radialStep i r ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

lemma radialStep_difference (i : ℕ) (r s : ℝ) :
    |radialStep i r-radialStep i s| ≤ min 1 (|r-s|/(2:ℝ)^i) := by
  have hr := radialStep_bounded i r
  have hs := radialStep_bounded i s
  apply le_min
  · exact abs_le.mpr ⟨by linarith [hr.1,hs.2], by linarith [hr.2,hs.1]⟩
  · unfold radialStep
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    rw [sub_self,abs_zero,max_eq_right (abs_nonneg _)]
    refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
    rw [sub_self,abs_zero,max_eq_right (abs_nonneg _)]
    rw [show 2-r/(2:ℝ)^i-(2-s/(2:ℝ)^i) = -( (r-s)/(2:ℝ)^i) by ring,
      abs_neg,abs_div,abs_of_pos (by positivity : (0:ℝ)<(2:ℝ)^i)]

lemma radialStep_off_band (i j k : ℕ) (r s : ℝ)
    (hr : (2:ℝ)^j ≤ r) (hr' : r ≤ (2:ℝ)^(j+1))
    (hs : (2:ℝ)^k ≤ s) (hs' : s ≤ (2:ℝ)^(k+1)) (hjk : j ≤ k)
    (hi : i < j ∨ k < i) : radialStep i r = radialStep i s := by
  rcases hi with hi|hi
  · rw [radialStep_eq_zero i ((pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show i + 1 ≤ j by omega)).trans hr),
      radialStep_eq_zero i ((pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show i + 1 ≤ k by omega)).trans hs)]
  · rw [radialStep_eq_one i (hr'.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show j + 1 ≤ i by omega))),
      radialStep_eq_one i (hs'.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show k + 1 ≤ i by omega)))]

lemma radial_shift_band (ε : ℝ) (hε : 0 ≤ ε) (m j k : ℕ) (g : ℕ → ℝ)
    (hg : ∀ i, 0 ≤ g i) (r s : ℝ)
    (hr : (2:ℝ)^j ≤ r) (hr' : r ≤ (2:ℝ)^(j+1))
    (hs : (2:ℝ)^k ≤ s) (hs' : s ≤ (2:ℝ)^(k+1)) (hjk : j ≤ k) :
    |radialShift ε m g r - radialShift ε m g s| ≤ ε *
      ∑ i ∈ (Finset.range m).filter (fun i => j ≤ i ∧ i ≤ k),
        g i * min 1 (|r-s|/(2:ℝ)^i) := by
  unfold radialShift
  rw [← mul_sub,abs_mul,abs_of_nonneg hε,← Finset.sum_sub_distrib]
  apply mul_le_mul_of_nonneg_left _ hε
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_sub,abs_mul,abs_of_nonneg (hg i)]
  by_cases hi : j ≤ i ∧ i ≤ k
  · rw [if_pos hi]
    exact mul_le_mul_of_nonneg_left (radialStep_difference i r s) (hg i)
  · rw [if_neg hi,radialStep_off_band i j k r s hr hr' hs hs' hjk (by omega),sub_self,abs_zero,mul_zero]

#print axioms radial_shift_band
end MarginalXY
