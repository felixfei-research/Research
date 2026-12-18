import GinibreBulkLadder

open scoped ENNReal
namespace GinibreWall
noncomputable section
private lemma seq_norm_summable (f : BulkSeqL2) : Summable (fun j => ‖f j‖^2) := by
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using (lp.memℓp f).summable (by norm_num)

private lemma seq_norm_eq (f : BulkSeqL2) : ‖f‖^2 = ∑' j, ‖f j‖^2 := by
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using lp.norm_rpow_eq_tsum (by norm_num : 0 < (2:ℝ≥0∞).toReal) f

def bulkSeqDownLM : BulkSeqL2 →ₗ[ℂ] BulkSeqL2 where
  toFun f := ⟨fun j => f (j+1), by
    apply memℓp_gen
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Function.comp_def] using
      (seq_norm_summable f).comp_injective Nat.succ_injective⟩
  map_add' f g := by ext j; rfl
  map_smul' c f := by ext j; rfl

lemma bulkSeqDownLM_apply (f : BulkSeqL2) (j : ℕ) : bulkSeqDownLM f j = f (j+1) := rfl

lemma bulkSeqDown_bound (f : BulkSeqL2) : ‖bulkSeqDownLM f‖ ≤ ‖f‖ := by
  have h := (seq_norm_summable f).tsum_eq_zero_add
  have h' : ‖bulkSeqDownLM f‖^2 ≤ ‖f‖^2 := by
    rw [seq_norm_eq,seq_norm_eq]
    simp_rw [bulkSeqDownLM_apply]
    rw [h]
    exact le_add_of_nonneg_left (sq_nonneg _)
  nlinarith [norm_nonneg (bulkSeqDownLM f),norm_nonneg f]

def bulkSeqDown : BulkSeqL2 →L[ℂ] BulkSeqL2 :=
  bulkSeqDownLM.mkContinuous 1 (by simpa using bulkSeqDown_bound)

def bulkSeqUpLM : BulkSeqL2 →ₗ[ℂ] BulkSeqL2 where
  toFun f := ⟨fun j => Nat.casesOn j 0 (fun k => f k), by
    apply memℓp_gen
    simp only [ENNReal.toReal_ofNat,Real.rpow_two]
    apply (summable_nat_add_iff 1).mp
    simpa using seq_norm_summable f⟩
  map_add' f g := by ext j; cases j <;> simp <;> rfl
  map_smul' c f := by ext j; cases j <;> simp <;> rfl

lemma bulkSeqUpLM_zero (f : BulkSeqL2) : bulkSeqUpLM f 0 = 0 := rfl
lemma bulkSeqUpLM_succ (f : BulkSeqL2) (j : ℕ) : bulkSeqUpLM f (j+1) = f j := rfl

lemma bulkSeqUp_norm (f : BulkSeqL2) : ‖bulkSeqUpLM f‖ = ‖f‖ := by
  have h := (seq_norm_summable (bulkSeqUpLM f)).tsum_eq_zero_add
  simp only [bulkSeqUpLM_zero, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0), zero_add,
    bulkSeqUpLM_succ] at h
  rw [← seq_norm_eq, ← seq_norm_eq] at h
  nlinarith [norm_nonneg (bulkSeqUpLM f),norm_nonneg f]

def bulkSeqUp : BulkSeqL2 →L[ℂ] BulkSeqL2 :=
  bulkSeqUpLM.mkContinuous 1 (by simp [bulkSeqUp_norm])

end
end GinibreWall
