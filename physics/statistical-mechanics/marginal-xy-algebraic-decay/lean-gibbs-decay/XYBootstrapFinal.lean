import XYBootstrapThree
open Set Filter Finset
open scoped Topology
noncomputable section
namespace MarginalXY

lemma choose_small_step (η C : ℝ) (hη : 0 < η) (hC : 0 ≤ C) :
    ∃ ε, 0 < ε ∧ ε ≤ η ∧ C*ε ≤ 1 := by
  let ε := min η (1/(1+C))
  have hp : 0 < 1+C := by linarith
  refine ⟨ε, lt_min hη (div_pos zero_lt_one hp), min_le_left _ _, ?_⟩
  apply (mul_le_mul_of_nonneg_left (min_le_right _ _) hC).trans
  rw [mul_one_div]
  exact (div_le_one hp).2 (by linarith)

-- The adjacent index denotes the enlarged envelope, not an induction assumption.
theorem all_three_profiles (F : ℕ → ℕ → ℝ) (A : ℕ → ℝ) (η : ℝ)
    (hη : 0 < η) (hη' : η ≤ 1) (hA : ∀ k, 0 ≤ A k)
    (hF0 : ∀ k i, 0 ≤ F k i) (hF1 : ∀ k i, F k i ≤ 1)
    (hmaster : ∀ k m ε, 0 < ε → ε ≤ η → ∀ g : ℕ → ℝ,
      (∀ i, 0 ≤ g i ∧ g i ≤ 1) →
      F k m ≤ rotationMajor (A k) ε (F (k+1)) g m) :
    ∀ k, ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, F k m ≤ Real.exp (-c*(m:ℝ)) := by
  have stage1 (k : ℕ) : ∃ b : ℝ, 0 < b ∧ b ≤ 1/2 ∧
      ∀ m, F k m ≤ ((m:ℝ)+1)^(-b) := by
    obtain ⟨ε,he0,he1,he2⟩ := choose_small_step η (8*A k) hη (by have := hA k; positivity)
    refine ⟨ε/2,by positivity,by linarith,fun m => ?_⟩
    refine (hmaster k m ε he0 he1 harmonic harmonic_bounds).trans ?_
    simpa [neg_div] using harmonic_first_stage (A k) ε (hA k) he0.le he2 (F (k+1)) (hF1 (k+1)) m
  have stage2 (k : ℕ) : ∃ b c : ℝ, 0 < b ∧ 0 < c ∧
      ∀ m : ℕ, F k m ≤ Real.exp (-c*(m:ℝ)^b) := by
    obtain ⟨b,hb0,hb1,hbF⟩ := stage1 (k+1)
    have hp : 0 < 1-b := by linarith
    obtain ⟨ε,he0,he1,he2⟩ := choose_small_step η (2*A k*(1+3/(1-b))) hη (by have := hA k; positivity)
    refine ⟨b,ε/2,hb0,by positivity,fun m => ?_⟩
    by_cases hm : m=0
    · simpa [hm,Real.zero_rpow hb0.ne'] using hF1 k 0
    have hm0 : 0 < m := Nat.pos_of_ne_zero hm
    have hpow : 0 ≤ (m:ℝ)^(b-1) ∧ (m:ℝ)^(b-1) ≤ 1 :=
      ⟨by positivity, Real.rpow_le_one_of_one_le_of_nonpos
        (by exact_mod_cast hm0) (by linarith)⟩
    have hcond : 2*A k*ε*(1+3/(1-b)) ≤ 1 := by nlinarith
    exact (hmaster k m ε he0 he1 _ (fun _ => hpow)).trans
      (power_second_stage (A k) ε b (hA k) he0.le hb0 hb1 hcond _ hbF m hm0)
  intro k
  obtain ⟨b,c,hb,hc,hlim⟩ := stage2 (k+1)
  have hs : Summable (F (k+1)) := (stretched_exp_summable b c hb hc).of_nonneg_of_le
    (hF0 _) hlim
  have hC : 0 ≤ 1+∑' i, F (k+1) i := add_nonneg zero_le_one (tsum_nonneg (hF0 _))
  obtain ⟨ε,he0,he1,he2⟩ := choose_small_step η (2*A k*(1+∑' i, F (k+1) i)) hη (by have := hA k; positivity)
  refine ⟨ε/2,by positivity,fun m => ?_⟩
  have hcond : 2*A k*ε*(1+∑' i, F (k+1) i) ≤ 1 := by nlinarith
  exact (hmaster k m ε he0 he1 (fun _ => 1) (fun _ => ⟨zero_le_one,le_rfl⟩)).trans
    (summable_final_stage (A k) ε (hA k) he0.le _ (hF0 _) hs hcond m)

#print axioms all_three_profiles
end MarginalXY
