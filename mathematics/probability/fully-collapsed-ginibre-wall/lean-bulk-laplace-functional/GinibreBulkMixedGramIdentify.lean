import GinibreBulkGramMixed
import GinibreBulkGramSymbol
import GinibreBulkGramPositive

open MeasureTheory Filter Set
open scoped ENNReal Topology Real ComplexConjugate

namespace GinibreWall
noncomputable section

lemma bulkCutoff_coeff_e (N : ℝ) (hN : 0 < N) (y₀ e : ℝ) (he : 0 < e) (f : BulkL2) (j : ℕ) :
    (bulkPhysicalBasis N hN y₀).repr (bulkDefFiniteCutoff N hN y₀ (bulkBandThreshold e) f) j =
      if bulkOscEigen N j < e then (bulkPhysicalBasis N hN y₀).repr f j else 0 := by
  rw [bulkDefFiniteCutoff_coeff,bulkThresholdFn,bulkFinR]
  have hLam : 0 ≤ bulkOscEigen N j := by unfold bulkOscEigen; positivity
  have hiff := bulk_inv_threshold_iff e (bulkOscEigen N j) he hLam
  by_cases h : bulkOscEigen N j < e
  · rw [if_pos (hiff.2 h),if_pos h,one_mul]
  · rw [if_neg (mt hiff.1 h),if_neg h,zero_mul]

lemma bulkOscEigen_succ_mono (N : ℝ) (hN : 0 < N) (j : ℕ) :
    bulkOscEigen N j ≤ bulkOscEigen N (j+1) := by
  unfold bulkOscEigen
  push_cast
  exact div_le_div_of_nonneg_right (by linarith) hN.le

lemma bulkLower_intertwines_small (N : ℝ) (hN : 0 < N) (y₀ e d : ℝ)
    (he : 0 < e) (hd : 0 < d) (hde : d ≤ e) (f : BulkL2) :
    bulkFiniteLower N hN y₀ e he (bulkDefFiniteCutoff N hN y₀ (bulkBandThreshold d) f) =
      bulkDefFiniteCutoff N hN y₀ (bulkBandThreshold d) (bulkFiniteLower N hN y₀ d hd f) := by
  apply (bulkPhysicalBasis N hN y₀).repr.injective
  ext j
  rw [bulkFiniteLower_coeff,bulkCutoff_coeff_e _ _ _ _ hd,bulkCutoff_coeff_e _ _ _ _ hd,bulkFiniteLower_coeff]
  by_cases h : bulkOscEigen N (j+1) < d
  · have hj : bulkOscEigen N j < d := (bulkOscEigen_succ_mono N hN j).trans_lt h
    simp [h,hj,h.trans_le hde]
  · by_cases hh : bulkOscEigen N j < d <;> simp [h,hh]

lemma bulkLower_small_commutes (N : ℝ) (hN : 0 < N) (y₀ d : ℝ) (hd : 0 < d) (f : BulkL2) :
    bulkFiniteLower N hN y₀ d hd (bulkDefFiniteCutoff N hN y₀ (bulkBandThreshold d) f) =
      bulkDefFiniteCutoff N hN y₀ (bulkBandThreshold d) (bulkFiniteLower N hN y₀ d hd f) :=
  bulkLower_intertwines_small N hN y₀ d d hd hd le_rfl f

lemma bulkFiniteTranslation_restrict_small (N : ℝ) (hN : 0 < N) (y₀ e d : ℝ)
    (he : 0 < e) (hd : 0 < d) (hde : d ≤ e) (u : ℝ) (f : BulkL2) :
    bulkFiniteTranslation N hN y₀ e he u (bulkDefFiniteCutoff N hN y₀ (bulkBandThreshold d) f) =
      bulkFiniteTranslation N hN y₀ d hd u (bulkDefFiniteCutoff N hN y₀ (bulkBandThreshold d) f) := by
  let P := bulkDefFiniteCutoff N hN y₀ (bulkBandThreshold d)
  let T := (-(u:ℂ)*Complex.I) • bulkFiniteLower N hN y₀ e he
  let S := (-(u:ℂ)*Complex.I) • bulkFiniteLower N hN y₀ d hd
  have HT (x : BulkL2) : T (P x) = P (S x) := by
    unfold T S P
    rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,map_smul,
      bulkLower_intertwines_small _ _ _ _ _ _ _ hde]
  have HS (x : BulkL2) : S (P x) = P (S x) := by
    unfold S P
    rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,map_smul,bulkLower_small_commutes]
  have hpow (k : ℕ) : (T^k) (P f) = P ((S^k) f) ∧ (S^k) (P f) = P ((S^k) f) := by
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [pow_succ',ContinuousLinearMap.mul_apply,ih.1,ih.2,HT,HS,and_self]
  change NormedSpace.exp ℂ T (P f) = NormedSpace.exp ℂ S (P f)
  rw [bulkOp_exp_eval,bulkOp_exp_eval]
  exact tsum_congr (fun k => congrArg (((k.factorial : ℂ)⁻¹) • ·) ((hpow k).1.trans (hpow k).2.symm))

theorem bulkFiniteGram_restrict_small (N : ℝ) (hN : 0 < N) (y₀ e d : ℝ)
    (he : 0 < e) (hd : 0 < d) (hde : d ≤ e) (a : ℝ) (f : BulkL2) :
    bulkFiniteGram N hN y₀ e he a (bulkDefFiniteCutoff N hN y₀ (bulkBandThreshold d) f) =
      bulkFiniteMixedGram N hN y₀ e d he hd a (bulkDefFiniteCutoff N hN y₀ (bulkBandThreshold d) f) := by
  unfold bulkFiniteGram bulkFiniteMixedGram
  rw [ContinuousLinearMap.integral_apply (bulkFiniteGramTerm_integrable _ _ _ _ _ _),
    ContinuousLinearMap.integral_apply (bulkFiniteMixedGramTerm_integrable _ _ _ _ _ _ _ _)]
  apply integral_congr_ae
  filter_upwards [] with u
  simp only [bulkFiniteGramTerm,bulkFiniteMixedGramTerm,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply]
  rw [bulkFiniteTranslation_restrict_small _ _ _ _ _ _ _ hde]

lemma bulkFiniteLower_complement_zero (N : ℝ) (hN : 0 < N) (y₀ e : ℝ) (he : 0 < e) (f : BulkL2) :
    bulkFiniteLower N hN y₀ e he (f-bulkDefFiniteCutoff N hN y₀ (bulkBandThreshold e) f) = 0 := by
  apply (bulkPhysicalBasis N hN y₀).repr.injective
  ext j
  rw [bulkFiniteLower_coeff,map_zero]
  simp only [lp.coeFn_zero,Pi.zero_apply]
  by_cases h : bulkOscEigen N (j+1) < e
  · rw [if_pos h,map_sub,lp.coeFn_sub,Pi.sub_apply,bulkCutoff_coeff_e _ _ _ _ he,
      if_pos h,sub_self,mul_zero]
  · exact if_neg h

lemma bulkFiniteRaise_complement_zero (N : ℝ) (hN : 0 < N) (y₀ e : ℝ) (he : 0 < e) (f : BulkL2) :
    bulkFiniteRaise N hN y₀ e he (f-bulkDefFiniteCutoff N hN y₀ (bulkBandThreshold e) f) = 0 := by
  apply (bulkPhysicalBasis N hN y₀).repr.injective
  ext j
  cases j with
  | zero => rw [bulkFiniteRaise_coeff_zero,map_zero]; rfl
  | succ j =>
    rw [bulkFiniteRaise_coeff_succ,map_zero]
    simp only [lp.coeFn_zero,Pi.zero_apply]
    by_cases h : bulkOscEigen N (j+1) < e
    · rw [if_pos h,map_sub,lp.coeFn_sub,Pi.sub_apply,bulkCutoff_coeff_e _ _ _ _ he,
        if_pos ((bulkOscEigen_succ_mono N hN j).trans_lt h),sub_self,mul_zero]
    · exact if_neg h

lemma bulkExp_fixes_if_annihilates (T : BulkEnd) (x : BulkL2) (hx : T x = 0) : NormedSpace.exp ℂ T x = x := by
  rw [bulkOp_exp_eval]
  rw [tsum_eq_single 0]
  · simp
  · intro k hk
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    simp [pow_succ,ContinuousLinearMap.mul_apply,hx]

theorem bulkFiniteGram_complement (N : ℝ) (hN : 0 < N) (y₀ e : ℝ) (he : 0 < e)
    (a : ℝ) (f : BulkL2) :
    let g := f-bulkDefFiniteCutoff N hN y₀ (bulkBandThreshold e) f
    bulkFiniteGram N hN y₀ e he a g = (∫ u in Ioi (0:ℝ), Real.exp (-2*a*u-u^2/N)) • g := by
  intro g
  have hl : bulkFiniteLower N hN y₀ e he g = 0 := bulkFiniteLower_complement_zero _ _ _ _ _ _
  have hr : bulkFiniteRaise N hN y₀ e he g = 0 := bulkFiniteRaise_complement_zero _ _ _ _ _ _
  have hi (u : ℝ) : bulkFiniteTranslation N hN y₀ e he u g = g := by
    apply bulkExp_fixes_if_annihilates
    simp [ContinuousLinearMap.smul_apply,hl]
  have hj (u : ℝ) : bulkFiniteTranslationStar N hN y₀ e he u g = g := by
    apply bulkExp_fixes_if_annihilates
    simp [ContinuousLinearMap.smul_apply,hr]
  unfold bulkFiniteGram
  rw [ContinuousLinearMap.integral_apply (bulkFiniteGramTerm_integrable _ _ _ _ _ _) g,←integral_smul_const]
  apply integral_congr_ae
  filter_upwards [] with u
  simp [bulkFiniteGramTerm,ContinuousLinearMap.mul_apply,hi,hj]

#print axioms bulkFiniteGram_restrict_small
#print axioms bulkFiniteGram_complement

end
end GinibreWall
