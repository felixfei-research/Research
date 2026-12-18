import GinibreBulkShiftStrong
import Mathlib.Analysis.Normed.Group.Tannery

open MeasureTheory Filter Set
open scoped ENNReal Topology Real

namespace GinibreWall
noncomputable section

abbrev BulkEnd := BulkL2 →L[ℂ] BulkL2

lemma bulkOp_pow_iterate (T : BulkEnd) (k : ℕ) (x : BulkL2) : (T^k) x = T^[k] x := by
  induction k with
  | zero => rfl
  | succ k hk => rw [pow_succ',ContinuousLinearMap.mul_apply,Function.iterate_succ_apply',hk]

lemma bulkOp_pow_norm (T : BulkEnd) (C : ℝ) (hC : 0 ≤ C) (hT : ∀ x, ‖T x‖ ≤ C * ‖x‖)
    (k : ℕ) (x : BulkL2) : ‖(T^k) x‖ ≤ C^k * ‖x‖ := by
  induction k with
  | zero => simp
  | succ k hk =>
    rw [pow_succ',ContinuousLinearMap.mul_apply,pow_succ',mul_assoc]
    exact (hT _).trans (mul_le_mul_of_nonneg_left hk hC)

lemma bulkOp_exp_eval (T : BulkEnd) (x : BulkL2) :
    NormedSpace.exp ℂ T x = ∑' k : ℕ, ((k.factorial : ℂ)⁻¹) • (T^k) x := by
  have hh := (ContinuousLinearMap.apply ℂ BulkL2 x).hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) T)
  exact hh.tsum_eq.symm

lemma bulkOp_exp_bound (T : BulkEnd) (C : ℝ) (hC : 0 ≤ C) (hT : ∀ x, ‖T x‖ ≤ C * ‖x‖)
    (x : BulkL2) : ‖NormedSpace.exp ℂ T x‖ ≤ Real.exp C * ‖x‖ := by
  let b := fun k : ℕ => C^k / (k.factorial : ℝ) * ‖x‖
  have hb := ((NormedSpace.expSeries_div_hasSum_exp ℝ C).mul_right ‖x‖)
  have hnorm (k : ℕ) : ‖((k.factorial : ℂ)⁻¹) • (T^k) x‖ ≤ b k := by
    unfold b
    rw [norm_smul,norm_inv,Complex.norm_natCast,div_eq_mul_inv]
    have hd := mul_le_mul_of_nonneg_left (bulkOp_pow_norm T C hC hT k x)
      (inv_nonneg.mpr (by positivity : 0 ≤ (k.factorial : ℝ)))
    nlinarith
  have hs : Summable (fun k : ℕ => ‖((k.factorial : ℂ)⁻¹) • (T^k) x‖) :=
    hb.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm
  rw [bulkOp_exp_eval]
  exact (norm_tsum_le_tsum_norm hs).trans
    ((hs.tsum_le_tsum hnorm hb.summable).trans_eq (by simpa [← Real.exp_eq_exp_ℝ] using hb.tsum_eq))

lemma bulkOp_strong_iterate_uniform (T : ℕ → BulkEnd) (U : BulkEnd)
    (C : ℝ) (hC : 0 ≤ C) (hT : ∀ n x, ‖T n x‖ ≤ C * ‖x‖)
    (h : ∀ x, Tendsto (fun n => T n x) atTop (𝓝 (U x))) (m : ℕ) (f : BulkL2) :
    Tendsto (fun n => ((T n)^m) f) atTop (𝓝 ((U^m) f)) := by
  induction m with
  | zero => simpa using tendsto_const_nhds (x := f)
  | succ m ih =>
    have he : Tendsto (fun n => T n (((T n)^m) f) - T n ((U^m) f)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hh : Tendsto (fun n => ‖((T n)^m) f - (U^m) f‖) atTop (𝓝 0) := by
        simpa using (ih.sub (tendsto_const_nhds (x := (U^m) f))).norm
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (by simpa using hh.const_mul C)
      rw [← map_sub]
      exact hT _ _
    have hh := he.add (h ((U^m) f))
    simpa only [sub_add_cancel, zero_add,pow_succ', ContinuousLinearMap.mul_apply] using hh

theorem bulkOp_exp_strong (T : ℕ → BulkEnd) (U : BulkEnd)
    (C : ℝ) (hC : 0 ≤ C) (hT : ∀ n x, ‖T n x‖ ≤ C * ‖x‖)
    (h : ∀ x, Tendsto (fun n => T n x) atTop (𝓝 (U x))) (f : BulkL2) :
    Tendsto (fun n => NormedSpace.exp ℂ (T n) f) atTop (𝓝 (NormedSpace.exp ℂ U f)) := by
  simp_rw [bulkOp_exp_eval]
  apply tendsto_tsum_of_dominated_convergence
    ((NormedSpace.expSeries_div_hasSum_exp ℝ C).summable.mul_right ‖f‖)
  · intro k
    exact (bulkOp_strong_iterate_uniform T U C hC hT h k f).const_smul _
  · filter_upwards [] with n k
    rw [norm_smul,norm_inv,Complex.norm_natCast,div_eq_mul_inv]
    have hh := mul_le_mul_of_nonneg_left (bulkOp_pow_norm (T n) C hC (hT n) k f)
      (inv_nonneg.mpr (by positivity : 0 ≤ (k.factorial : ℝ)))
    nlinarith

def bulkFiniteTranslation (N : ℝ) (hN : 0 < N) (y₀ e : ℝ) (he : 0 < e) (u : ℝ) : BulkEnd :=
  NormedSpace.exp ℂ ((-(u:ℂ) * Complex.I) • bulkFiniteLower N hN y₀ e he)

def bulkLimitTranslation (y₀ e : ℝ) (he : 0 < e) (u : ℝ) : BulkEnd :=
  NormedSpace.exp ℂ ((-(u:ℂ) * Complex.I) • bulkLimitShift y₀ e 1 he (by norm_num))

def bulkFiniteTranslationStar (N : ℝ) (hN : 0 < N) (y₀ e : ℝ) (he : 0 < e) (u : ℝ) : BulkEnd :=
  NormedSpace.exp ℂ (((u:ℂ) * Complex.I) • bulkFiniteRaise N hN y₀ e he)

def bulkLimitTranslationStar (y₀ e : ℝ) (he : 0 < e) (u : ℝ) : BulkEnd :=
  NormedSpace.exp ℂ (((u:ℂ) * Complex.I) • bulkLimitShift y₀ e (-1) he (by norm_num))

theorem bulkFiniteTranslation_bound (N : ℝ) (hN : 0 < N) (y₀ e : ℝ) (he : 0 < e) (u : ℝ) (f : BulkL2) :
    ‖bulkFiniteTranslation N hN y₀ e he u f‖ ≤ Real.exp (|u| * Real.sqrt e) * ‖f‖ := by
  apply bulkOp_exp_bound _ _ (by positivity)
  intro x
  simp only [ContinuousLinearMap.smul_apply, norm_smul, norm_mul,norm_neg,Complex.norm_real,
    Complex.norm_I,Real.norm_eq_abs,mul_one,mul_assoc]
  exact mul_le_mul_of_nonneg_left (bulkFiniteLower_bound N hN y₀ e he x) (abs_nonneg _)

theorem bulkFiniteTranslationStar_bound (N : ℝ) (hN : 0 < N) (y₀ e : ℝ) (he : 0 < e) (u : ℝ) (f : BulkL2) :
    ‖bulkFiniteTranslationStar N hN y₀ e he u f‖ ≤ Real.exp (|u| * Real.sqrt e) * ‖f‖ := by
  apply bulkOp_exp_bound _ _ (by positivity)
  intro x
  simp only [ContinuousLinearMap.smul_apply, norm_smul, norm_mul,Complex.norm_real,
    Complex.norm_I,Real.norm_eq_abs,mul_one,mul_assoc]
  exact mul_le_mul_of_nonneg_left (bulkFiniteRaise_bound N hN y₀ e he x) (abs_nonneg _)

theorem bulk_actual_translation_strong (y₀ e : ℝ) (he : 0 < e) (u : ℝ) (f : BulkL2) :
    Tendsto (fun n => bulkFiniteTranslation (bulkN n) (bulkN_pos n) y₀ e he u f) atTop
      (𝓝 (bulkLimitTranslation y₀ e he u f)) := by
  apply bulkOp_exp_strong _ _ (|u| * Real.sqrt e) (by positivity)
  · intro n x
    simp only [ContinuousLinearMap.smul_apply,norm_smul,norm_mul,norm_neg,Complex.norm_real,
      Complex.norm_I,Real.norm_eq_abs,mul_one,mul_assoc]
    exact mul_le_mul_of_nonneg_left (bulkFiniteLower_bound _ _ _ _ _ _) (abs_nonneg _)
  · intro x
    exact (bulk_actual_shift_strong_lower y₀ e he x).const_smul (-(u:ℂ)*Complex.I)

theorem bulk_actual_translationStar_strong (y₀ e : ℝ) (he : 0 < e) (u : ℝ) (f : BulkL2) :
    Tendsto (fun n => bulkFiniteTranslationStar (bulkN n) (bulkN_pos n) y₀ e he u f) atTop
      (𝓝 (bulkLimitTranslationStar y₀ e he u f)) := by
  apply bulkOp_exp_strong _ _ (|u| * Real.sqrt e) (by positivity)
  · intro n x
    simp only [ContinuousLinearMap.smul_apply,norm_smul,norm_mul,Complex.norm_real,
      Complex.norm_I,Real.norm_eq_abs,mul_one,mul_assoc]
    exact mul_le_mul_of_nonneg_left (bulkFiniteRaise_bound _ _ _ _ _ _) (abs_nonneg _)
  · intro x
    exact (bulk_actual_shift_strong_raise y₀ e he x).const_smul ((u:ℂ)*Complex.I)

#print axioms bulk_actual_translation_strong
#print axioms bulk_actual_translationStar_strong

end
end GinibreWall
