import RKBoundedSmoothSlice
open scoped BigOperators InnerProductSpace ContDiff NNReal
open Set Metric MeasureTheory
namespace RKExactExtension
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
noncomputable section
theorem smooth_time_gluing_bounded {I : Type*} [Fintype I] (τ : I → ℝ) (ht : Function.Injective τ)
    (v : I → H → H) (hv : ∀ i, ContDiff ℝ ∞ (v i))
    (L : ℝ) (hL : 0 ≤ L)
    (hlip : ∀ i x y, ‖v i x - v i y‖ ≤ L*‖x-y‖)
    (hsem : ∀ i x, ⟪x,v i x⟫_ℝ ≤ 0)
    (hbound : ∀ i, ∃ M : ℝ, ∀ x, ‖v i x‖ ≤ M) :
    ∃ f : ℝ × H → H, (∃ M : ℝ, ∀ x, ‖f x‖≤M) ∧ ContDiff ℝ ∞ f ∧
      (∀ i x, f (τ i,x) = v i x) ∧
      (∀ t x, ⟪x,f (t,x)⟫_ℝ ≤ 0) ∧
      ∀ t x y, ‖f (t,x)-f (t,y)‖ ≤ L*‖x-y‖ := by
  classical
  obtain ⟨r,hr,hsep⟩ := exists_separation_radius τ ht
  let ψ (i : I) : ContDiffBump (τ i) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let f (z : ℝ × H) := ∑ i, ψ i z.1 • v i z.2
  have hh (s : ℝ) (i j : I) (hi : ψ i s ≠ 0) (hj : ψ j s ≠ 0) : i=j := by
    by_contra hn
    have h1 : dist s (τ i) < r := by
      have hh : s ∈ Function.support (ψ i) := hi
      rwa [(ψ i).support_eq,mem_ball] at hh
    have h2 : dist s (τ j) < r := by
      have hh : s ∈ Function.support (ψ j) := hj
      rwa [(ψ j).support_eq,mem_ball] at hh
    have htr := dist_triangle (τ i) s (τ j)
    rw [dist_comm (τ i) s] at htr
    linarith [hsep i j hn]
  choose M hM using hbound
  have hB : ∃ B : ℝ, ∀ z, ‖f z‖≤B := by
    refine ⟨∑ i, M i,fun z=>?_⟩
    dsimp [f]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _=>?_)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (ψ i).nonneg]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ψ i).le_one).trans (hM i z.2)
  refine ⟨f,hB,ContDiff.sum (fun i (_ : i ∈ Finset.univ) =>
    ((ψ i).contDiff.comp contDiff_fst).smul ((hv i).comp contDiff_snd)),?_,?_,?_⟩
  · intro i x
    have hone : ψ i (τ i) = 1 :=
      (ψ i).one_of_mem_closedBall (mem_closedBall_self ((ψ i).rIn_pos.le))
    dsimp [f]
    rw [Finset.sum_eq_single i]
    · simp [hone]
    · intro j _ hji
      have hz : ψ j (τ i) = 0 := not_not.mp fun h =>
        hji (hh _ _ _ h (by rw [hone]; norm_num))
      simp [hz]
    · simp
  · intro t x
    dsimp [f]
    rw [inner_sum]
    apply Finset.sum_nonpos
    intro i _
    rw [real_inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos (ψ i).nonneg (hsem i x)
  · intro t x y
    by_cases h : ∃ i, ψ i t ≠ 0
    · obtain ⟨i,hi⟩ := h
      have hv1 (z : H) : f (t,z) = ψ i t • v i z := by
        apply Finset.sum_eq_single i
        · intro j _ hji
          have hz : ψ j t = 0 := not_not.mp (fun h => hji (hh _ _ _ h hi))
          simp [hz]
        · simp
      rw [hv1 x,hv1 y,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (ψ i).nonneg]
      exact (mul_le_mul_of_nonneg_left (hlip i x y) (ψ i).nonneg).trans
        (by simpa using mul_le_mul_of_nonneg_right (ψ i).le_one (mul_nonneg hL (norm_nonneg _)))
    · have hz (i : I) : ψ i t = 0 := by by_contra hi; exact h ⟨i,hi⟩
      simp [f,hz]
      positivity
end
end RKExactExtension
#print axioms RKExactExtension.smooth_time_gluing_bounded
