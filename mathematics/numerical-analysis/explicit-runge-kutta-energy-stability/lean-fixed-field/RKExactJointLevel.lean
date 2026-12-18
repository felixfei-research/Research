import RKSharpInterpolation

namespace RKExactExtension
open scoped BigOperators InnerProductSpace ContDiff NNReal
open Set Metric
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem smooth_exact_level_with_joint_bound {I : Type*} [Fintype I]
    (τ : I → ℝ) (v : I → H → H) (ψ : ContDiffBump (0:ℝ))
    (r L B : ℝ) (K : ℝ≥0) (hr : 0 < r) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hOut : ψ.rOut = 1) (hψ : LipschitzWith K ψ)
    (hsep : ∀ i j, i ≠ j → r ≤ dist (τ i) (τ j))
    (hv : ∀ i, ContDiff ℝ ∞ (v i)) (hsem : ∀ i x, ⟪x,v i x⟫_ℝ ≤ 0)
    (hSup : ∀ i x, ‖v i x‖ ≤ B)
    (hLip : ∀ i x y, ‖v i x-v i y‖ ≤ L*‖x-y‖) :
    ∃ F : ℝ × H → H, ContDiff ℝ ∞ F ∧
      (∀ i x, F (τ i,x) = v i x) ∧ (∀ t x, ⟪x,F (t,x)⟫_ℝ ≤ 0) ∧
      (∀ t x, ‖F (t,x)‖ ≤ (Fintype.card I : ℝ)*B) ∧
      (∀ x y, ‖F x-F y‖ ≤ (Fintype.card I : ℝ)*(L+((K:ℝ)/r)*B)*‖x-y‖) ∧
      (∀ t x, (∀ i, r ≤ dist t (τ i) ∨ v i x = 0) → F (t,x)=0) := by
  classical
  let χ (i : I) : ℝ → ℝ := fun t => ψ (r⁻¹ * (t-τ i))
  let F (z : ℝ × H) := ∑ i, χ i z.1 • v i z.2
  have hφ (i : I) (t : ℝ) : 0 ≤ χ i t ∧ χ i t ≤ 1 := ⟨ψ.nonneg,ψ.le_one⟩
  have hzero (i : I) (t : ℝ) (ht : r ≤ dist t (τ i)) : χ i t = 0 := by
    apply ψ.zero_of_le_dist
    rw [hOut,dist_zero_right,Real.norm_eq_abs,abs_mul,abs_of_pos (inv_pos.mpr hr),
      ← div_eq_inv_mul,le_div_iff₀ hr,one_mul,← Real.dist_eq]
    exact ht
  have hone (i : I) : χ i (τ i)=1 := by
    dsimp [χ]
    rw [sub_self,mul_zero]
    exact ψ.one_of_mem_closedBall (mem_closedBall_self ψ.rIn_pos.le)
  have hl (i : I) (t s : ℝ) : |χ i t-χ i s| ≤ ((K:ℝ)/r)*|t-s| := by
    have hx := hψ.dist_le_mul (r⁻¹*(t-τ i)) (r⁻¹*(s-τ i))
    rw [Real.dist_eq,Real.dist_eq,← mul_sub,sub_sub_sub_cancel_right,abs_mul,
      abs_of_pos (inv_pos.mpr hr)] at hx
    exact hx.trans (le_of_eq (by ring))
  refine ⟨F,?_,?_,?_,?_,?_,?_⟩
  · exact ContDiff.sum (fun i (_ : i ∈ Finset.univ) =>
      (ψ.contDiff.comp (contDiff_const.mul (contDiff_fst.sub contDiff_const))).smul
        ((hv i).comp contDiff_snd))
  · intro i x
    dsimp [F]
    rw [Finset.sum_eq_single i]
    · simp [hone]
    · intro j _ hji
      simp [hzero j _ (hsep i j hji.symm)]
    · simp
  · intro t x
    dsimp [F]
    rw [inner_sum]
    exact Finset.sum_nonpos fun i _ => by
      rw [real_inner_smul_right]
      exact mul_nonpos_of_nonneg_of_nonpos (hφ i t).1 (hsem i x)
  · intro t x
    calc
      ‖F (t,x)‖ ≤ ∑ i, ‖χ i t • v i x‖ := norm_sum_le _ _
      _ ≤ ∑ _i : I, B := Finset.sum_le_sum fun i _ => by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hφ i t).1]
        exact (mul_le_mul_of_nonneg_right (hφ i t).2 (norm_nonneg _)).trans (by simpa using hSup i x)
      _ = _ := by simp
  · intro x y
    have ht : |x.1-y.1| ≤ ‖x-y‖ := by simpa [Real.norm_eq_abs] using (norm_fst_le (x-y))
    have hs : ‖x.2-y.2‖ ≤ ‖x-y‖ := norm_snd_le (x-y)
    rw [show F x-F y = ∑ i, (χ i x.1 • v i x.2-χ i y.1 • v i y.2) by
      simp [F,Finset.sum_sub_distrib]]
    calc
      _ ≤ ∑ i, ‖χ i x.1 • v i x.2-χ i y.1 • v i y.2‖ := norm_sum_le _ _
      _ ≤ ∑ _i : I, (L+((K:ℝ)/r)*B)*‖x-y‖ := by
        apply Finset.sum_le_sum
        intro i _
        rw [show χ i x.1 • v i x.2-χ i y.1 • v i y.2 =
          χ i x.1 • (v i x.2-v i y.2)+(χ i x.1-χ i y.1) • v i y.2 by
          simp [smul_sub,sub_smul] <;> abel]
        apply (norm_add_le _ _).trans
        rw [norm_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hφ i x.1).1,add_mul]
        apply add_le_add
        · exact ((mul_le_mul_of_nonneg_right (hφ i x.1).2 (norm_nonneg _)).trans
            (by simpa using hLip i x.2 y.2)).trans (mul_le_mul_of_nonneg_left hs hL)
        · have hc : 0 ≤ (K:ℝ)/r := by positivity
          have hh := (hl i x.1 y.1).trans (mul_le_mul_of_nonneg_left ht hc)
          exact (mul_le_mul hh (hSup i y.2) (norm_nonneg _) (by positivity)).trans
            (le_of_eq (by ring))
      _ = _ := by simp <;> ring
  · intro t x hz
    unfold F
    apply Finset.sum_eq_zero
    intro i _
    rcases hz i with h | h
    · simp [hzero i t h]
    · simp [h]

end
end RKExactExtension
