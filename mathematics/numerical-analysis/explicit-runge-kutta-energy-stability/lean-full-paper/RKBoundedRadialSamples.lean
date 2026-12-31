import RKSharpInterpolation
open scoped BigOperators InnerProductSpace ContDiff NNReal
open Set Metric MeasureTheory
namespace RKExactExtension
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
noncomputable section
theorem scaled_radial_data_bounded
    {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → H) (a : I → ℝ) (ha : ∀ i, 0 ≤ a i)
    (ψ : ContDiffBump (0 : H)) (hOut : ψ.rOut = 1)
    (K : ℝ≥0) (hψ : LipschitzWith K ψ)
    (r R : ℝ) (hr : 0 < r) (hR : 0 ≤ R)
    (hball : ∀ i, ‖p i‖+r ≤ R)
    (hsep : ∀ i j, i ≠ j → r ≤ dist (p i) (p j)) :
    ∃ b : H → H, (∃ M : ℝ, ∀ x, ‖b x‖≤M) ∧ ContDiff ℝ ∞ b ∧ (∀ x, ⟪x,b x⟫_ℝ ≤ 0) ∧
      (∀ i, b (p i) = -(a i • p i)) ∧
      ∀ x y, ‖b x-b y‖ ≤ ((∑ i,a i)*(1+R*(K:ℝ)/r))*‖x-y‖ := by
  let χ (i : I) := bumpAtScale ψ r (p i)
  have h0 (i : I) (x : H) : 0 ≤ χ i x := ψ.nonneg
  have h1 (i : I) (x : H) : χ i x ≤ 1 := ψ.le_one
  have hC : 0 ≤ (K:ℝ)/r := div_nonneg K.2 (le_of_lt hr)
  have hb (i : I) (x : H) (hx : χ i x ≠ 0) : ‖x‖ ≤ R := by
    have he : ‖r⁻¹ • (x-p i)‖ < 1 := by
      have hsu : r⁻¹ • (x-p i) ∈ Function.support ψ := hx
      rwa [ψ.support_eq,hOut,mem_ball,dist_zero_right] at hsu
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)] at he
    have hn : ‖x-p i‖ < r := by
      rw [← div_eq_inv_mul,div_lt_iff₀ hr,one_mul] at he
      exact he
    have ht := norm_add_le (x-p i) (p i)
    rw [sub_add_cancel] at ht
    linarith [hball i]
  have hl (i : I) (x y : H) : |χ i x-χ i y| ≤ (K:ℝ)/r*‖x-y‖ := by
    have hh := hψ.dist_le_mul (r⁻¹ • (x-p i)) (r⁻¹ • (y-p i))
    change |χ i x-χ i y| ≤ _ 
    rw [Real.dist_eq,dist_eq_norm,← smul_sub,sub_sub_sub_cancel_right,norm_smul,
      Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)] at hh
    calc
      _ ≤ (K:ℝ)*(r⁻¹*‖x-y‖) := hh
      _ = _ := by ring
  let b (x : H) := -(∑ i, (a i * χ i x) • x)
  refine ⟨b,?_,?_, ?_, ?_, ?_⟩
  · refine ⟨∑ i,a i*R,fun x=>?_⟩
    dsimp [b]
    rw [norm_neg]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _=>?_)
    by_cases hx : χ i x=0
    · simp [hx,mul_nonneg (ha i) hR]
    · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (ha i) (h0 i x))]
      exact mul_le_mul (mul_le_of_le_one_right (ha i) (h1 i x)) (hb i x hx) (norm_nonneg _) (ha i)
  · have hs (i : I) : ContDiff ℝ ∞ (χ i) :=
      ψ.contDiff.comp (contDiff_const.smul (contDiff_id.sub contDiff_const))
    exact (ContDiff.sum (fun i (_ : i ∈ Finset.univ) =>
      (contDiff_const.mul (hs i)).smul contDiff_id)).neg
  · intro x
    dsimp [b]
    rw [inner_neg_right,inner_sum,neg_nonpos]
    apply Finset.sum_nonneg
    intro i _
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
    exact mul_nonneg (mul_nonneg (ha i) (h0 i x)) (sq_nonneg _)
  · intro i
    dsimp [b]
    congr 1
    rw [Finset.sum_eq_single i]
    · have hh : χ i (p i) = 1 := by
        dsimp [χ,bumpAtScale]
        rw [sub_self,smul_zero]
        exact ψ.one_of_mem_closedBall (mem_closedBall_self (le_of_lt ψ.rIn_pos))
      simp [hh]
    · intro j _ hji
      have hh : χ j (p i) = 0 := by
        apply ψ.zero_of_le_dist
        rw [hOut,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),
          ← div_eq_inv_mul,le_div_iff₀ hr,one_mul,← dist_eq_norm]
        exact hsep i j hji.symm
      simp [hh]
    · simp
  · intro x y
    have he : b x-b y = -(∑ i, a i • (χ i x • x-χ i y • y)) := by
      dsimp [b]
      simp_rw [smul_sub,Finset.sum_sub_distrib,← mul_smul]
      abel
    rw [he,norm_neg]
    calc
      _ ≤ ∑ i, ‖a i • (χ i x • x - χ i y • y)‖ := norm_sum_le _ _
      _ ≤ ∑ i, a i*((1+R*((K:ℝ)/r))*‖x-y‖) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (ha i)]
        exact mul_le_mul_of_nonneg_left (radial_bump_lipschitz _ _ _ hC hR (h0 i) (h1 i) (hb i) (hl i) x y) (ha i)
      _ = _ := by rw [← Finset.sum_mul]; ring
end
end RKExactExtension
#print axioms RKExactExtension.scaled_radial_data_bounded
