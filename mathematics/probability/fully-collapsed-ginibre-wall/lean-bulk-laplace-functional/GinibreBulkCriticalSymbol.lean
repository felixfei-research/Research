import GinibreBulkMixedGramIdentify

open MeasureTheory Filter Set
open scoped ENNReal Topology Real ComplexConjugate

namespace GinibreWall
noncomputable section

def bulkLimitInverseSymbol (y₀ e a : ℝ) (he : 0 < e) (ha : Real.sqrt e ≤ a) : BulkEnd :=
  let F := bulkFourierL2Unitary
  let s : ℝ → ℂ := fun p => ((bulkGramDecay y₀ e a p/(a+Real.sqrt e) : ℝ):ℂ)
  (2*(a+Real.sqrt e) : ℝ) • F.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((bulkLpMul s (Complex.continuous_ofReal.measurable.comp ((bulkGramDecay_meas _ _ _).div_const _))
      (fun p => by
        have h0 : 0 ≤ bulkGramDecay y₀ e a p := le_trans (sub_nonneg.mpr ha)
          (bulkGramDecay_lower y₀ e a p he ha)
        have hpos : 0 < a+Real.sqrt e := by linarith [Real.sqrt_pos.2 he]
        rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (div_nonneg h0 hpos.le),div_le_one hpos]
        unfold bulkGramDecay
        split
        next h =>
          unfold bulkEnergy at h
          by_contra hh
          nlinarith [sq_nonneg y₀,Real.sq_sqrt he.le,Real.sqrt_nonneg e]
        next => linarith [Real.sqrt_nonneg e])).comp F.toContinuousLinearEquiv.toContinuousLinearMap)

lemma bulkLimitInverseSymbol_ae (y₀ e a : ℝ) (he : 0 < e) (ha : Real.sqrt e ≤ a) (f : BulkL2) :
    bulkFourierL2Unitary (bulkLimitInverseSymbol y₀ e a he ha f) =ᵐ[volume]
      fun p => ((2*bulkGramDecay y₀ e a p : ℝ):ℂ) * bulkFourierL2Unitary f p := by
  let F := bulkFourierL2Unitary
  let c := a+Real.sqrt e
  let s : ℝ → ℂ := fun p => ((bulkGramDecay y₀ e a p/c : ℝ):ℂ)
  have hm : Measurable s := Complex.continuous_ofReal.measurable.comp ((bulkGramDecay_meas _ _ _).div_const _)
  have hb : ∀ p, ‖s p‖ ≤ 1 := by
    intro p
    have h0 : 0 ≤ bulkGramDecay y₀ e a p := le_trans (sub_nonneg.mpr ha)
      (bulkGramDecay_lower y₀ e a p he ha)
    have hpos : 0 < c := by unfold c; linarith [Real.sqrt_pos.2 he]
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (div_nonneg h0 hpos.le),div_le_one hpos]
    unfold bulkGramDecay
    dsimp [c]
    split
    next h =>
      unfold bulkEnergy at h
      by_contra hh
      nlinarith [sq_nonneg y₀,Real.sq_sqrt he.le,Real.sqrt_nonneg e]
    next => linarith [Real.sqrt_nonneg e]
  have hc : c ≠ 0 := by unfold c; linarith [Real.sqrt_pos.2 he]
  have h : bulkLimitInverseSymbol y₀ e a he ha f =
      ((2*c : ℝ):ℂ) • F.symm (bulkLpMul s hm hb (F f)) := by
    unfold bulkLimitInverseSymbol
    simp [c,s,F,← IsScalarTower.algebraMap_smul ℂ]
  rw [h,map_smul]
  change ((2*c : ℝ):ℂ) • F (F.symm _) =ᵐ[volume] _
  rw [F.apply_symm_apply]
  filter_upwards [Lp.coeFn_smul ((2*c : ℝ):ℂ) (bulkLpMul s hm hb (F f)),
    bulkLpMulLM_ae s hm hb (F f)] with p hp hq
  rw [hp,Pi.smul_apply,smul_eq_mul]
  change bulkLpMul s hm hb (F f) p = _ at hq
  rw [hq,←mul_assoc]
  unfold s
  rw [← Complex.ofReal_mul]
  congr 2
  field_simp [hc]

lemma bulkDefLimitCutoff_ae_e (y₀ e : ℝ) (he : 0 < e) (f : BulkL2) :
    bulkFourierL2Unitary (bulkDefLimitCutoff y₀ (bulkBandThreshold e) f) =ᵐ[volume]
      fun p => if bulkEnergy y₀ p < e then bulkFourierL2Unitary f p else 0 := by
  filter_upwards [bulkDefLimitCutoff_ae y₀ (bulkBandThreshold e) f] with p hp
  rw [hp,bulkThresholdFn,bulkLimR]
  have hiff := bulk_inv_threshold_iff e (bulkEnergy y₀ p) he (by unfold bulkEnergy; positivity)
  by_cases h : bulkEnergy y₀ p < e
  · simp [h,hiff.2 h]
  · simp [h,mt hiff.1 h]

lemma bulkLimitTranslation_ae (y₀ e : ℝ) (he : 0 < e) (u : ℝ) (x : BulkL2) :
    bulkFourierL2Unitary (bulkLimitTranslation y₀ e he u x) =ᵐ[volume]
      fun p => Complex.exp (if bulkEnergy y₀ p < e then
        (-(u:ℂ)*Complex.I)*bulkShiftPhase y₀ p 1 else 0) * bulkFourierL2Unitary x p := by
  apply bulkFourier_exp_mul_ae
  intro f
  simp only [ContinuousLinearMap.smul_apply,map_smul]
  filter_upwards [bulkLimitShift_ae y₀ e 1 he (by norm_num) f,
    Lp.coeFn_smul (-(u:ℂ)*Complex.I) (bulkFourierL2Unitary (bulkLimitShift y₀ e 1 he (by norm_num) f))] with p hp hq
  rw [hq,Pi.smul_apply,smul_eq_mul,hp]
  split <;> simp [mul_assoc]

lemma bulkLimitTranslationStar_ae (y₀ e : ℝ) (he : 0 < e) (u : ℝ) (x : BulkL2) :
    bulkFourierL2Unitary (bulkLimitTranslationStar y₀ e he u x) =ᵐ[volume]
      fun p => Complex.exp (if bulkEnergy y₀ p < e then
        ((u:ℂ)*Complex.I)*bulkShiftPhase y₀ p (-1) else 0) * bulkFourierL2Unitary x p := by
  apply bulkFourier_exp_mul_ae
  intro f
  simp only [ContinuousLinearMap.smul_apply,map_smul]
  filter_upwards [bulkLimitShift_ae y₀ e (-1) he (by norm_num) f,
    Lp.coeFn_smul ((u:ℂ)*Complex.I) (bulkFourierL2Unitary (bulkLimitShift y₀ e (-1) he (by norm_num) f))] with p hp hq
  rw [hq,Pi.smul_apply,smul_eq_mul,hp]
  split <;> simp [mul_assoc]

theorem bulkLimitMixedGram_restrict_small (y₀ e d : ℝ) (he : 0 < e) (hd : 0 < d) (hde : d ≤ e)
    (a : ℝ) (ha : Real.sqrt e+Real.sqrt d < 2*a) (had : Real.sqrt d < a) (f : BulkL2) :
    let x := bulkDefLimitCutoff y₀ (bulkBandThreshold d) f
    bulkLimitMixedGram y₀ e d he hd a x = bulkLimitGram y₀ d hd a x := by
  intro x
  unfold bulkLimitMixedGram bulkLimitGram
  rw [ContinuousLinearMap.integral_apply (bulkLimitMixedGramTerm_integrable _ _ _ _ _ _ ha) x,
    ContinuousLinearMap.integral_apply (bulkLimitGramTerm_integrable _ _ _ _ had) x]
  apply integral_congr_ae
  filter_upwards [] with u
  simp only [bulkLimitMixedGramTerm,bulkLimitGramTerm,ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply]
  congr 1
  apply bulkFourierL2Unitary.injective
  apply Lp.ext
  filter_upwards [bulkLimitTranslationStar_ae y₀ e he u (bulkLimitTranslation y₀ d hd u x),
    bulkLimitTranslationStar_ae y₀ d hd u (bulkLimitTranslation y₀ d hd u x),
    bulkLimitTranslation_ae y₀ d hd u x,bulkDefLimitCutoff_ae_e y₀ d hd f] with p hp hq ht hx
  change bulkFourierL2Unitary x p = _ at hx
  rw [hp,hq,ht,hx]
  by_cases hh : bulkEnergy y₀ p < d
  · simp [hh,hh.trans_le hde]
  · simp [hh]

theorem bulkLimitInverseSymbol_correct_small (y₀ e d a : ℝ) (he : 0 < e) (hd : 0 < d)
    (hde : d ≤ e) (ha : Real.sqrt e ≤ a) (had : Real.sqrt d < a) (f : BulkL2) :
    bulkLimitGram y₀ d hd a (bulkDefLimitCutoff y₀ (bulkBandThreshold d)
      (bulkLimitInverseSymbol y₀ e a he ha f)) =
      bulkDefLimitCutoff y₀ (bulkBandThreshold d) f := by
  rw [bulk_actual_limit_gram_symbol _ _ _ hd had]
  apply bulkFourierL2Unitary.injective
  apply Lp.ext
  filter_upwards [bulkLimitGramSymbolOp_ae y₀ d a hd had (bulkDefLimitCutoff y₀ (bulkBandThreshold d)
      (bulkLimitInverseSymbol y₀ e a he ha f)),
    bulkDefLimitCutoff_ae_e y₀ d hd (bulkLimitInverseSymbol y₀ e a he ha f),
    bulkLimitInverseSymbol_ae y₀ e a he ha f,bulkDefLimitCutoff_ae_e y₀ d hd f] with p hp hq hs hr
  rw [hp,hq,hs,hr]
  by_cases h : bulkEnergy y₀ p < d
  · have hh : bulkGramDecay y₀ d a p = bulkGramDecay y₀ e a p := by
      unfold bulkGramDecay
      rw [if_pos h,if_pos (h.trans_le hde)]
    have hne : (2*bulkGramDecay y₀ e a p : ℝ) ≠ 0 := by
      have hp := bulkGramDecay_lower y₀ d a p hd had.le
      rw [hh] at hp
      linarith
    rw [if_pos h,if_pos h,bulkGramSymbol,hh,← mul_assoc,← Complex.ofReal_mul,inv_mul_cancel₀ hne,
      Complex.ofReal_one,one_mul]
  · simp [h]

#print axioms bulkLimitMixedGram_restrict_small
#print axioms bulkLimitInverseSymbol_correct_small

end
end GinibreWall
