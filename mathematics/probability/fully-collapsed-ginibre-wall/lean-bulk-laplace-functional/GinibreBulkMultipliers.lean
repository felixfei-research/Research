import GinibreBulkPlancherel

open MeasureTheory Set Filter
open scoped ENNReal

namespace GinibreWall

abbrev BulkSeqL2 := lp (fun _ : ℕ => ℂ) 2

private lemma bulkSeqSquare_summable (f : BulkSeqL2) : Summable (fun k => ‖f k‖^2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp f).summable (by norm_num)

private lemma bulkSeqMul_mem (a : ℕ → ℂ) (ha : ∀ k, ‖a k‖ ≤ 1) (f : BulkSeqL2) :
    Memℓp (fun k => a k * f k) 2 := by
  apply memℓp_gen
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  refine (bulkSeqSquare_summable f).of_nonneg_of_le
    (g := fun k : ℕ => ‖a k * f k‖ ^ (2 : ℕ)) (fun _ => sq_nonneg _) ?_ 
  intro k
  change ‖a k * f k‖^2 ≤ ‖f k‖^2
  rw [norm_mul]
  gcongr
  have h := mul_le_mul_of_nonneg_right (ha k) (norm_nonneg (f k))
  simpa using h

noncomputable def bulkSeqMulLM (a : ℕ → ℂ) (ha : ∀ k, ‖a k‖ ≤ 1) :
    BulkSeqL2 →ₗ[ℂ] BulkSeqL2 where
  toFun f := ⟨_, bulkSeqMul_mem a ha f⟩
  map_add' f g := by
    ext k
    change a k * (f k + g k) = a k * f k + a k * g k
    rw [mul_add]
  map_smul' z f := by
    ext k
    change a k * (z * f k) = z * (a k * f k)
    ring

lemma bulkSeqMulLM_apply (a : ℕ → ℂ) (ha : ∀ k, ‖a k‖ ≤ 1) (f : BulkSeqL2) (k : ℕ) :
    bulkSeqMulLM a ha f k = a k * f k := rfl

theorem bulkSeqMul_contraction (a : ℕ → ℂ) (ha : ∀ k, ‖a k‖ ≤ 1) (f : BulkSeqL2) :
    ‖bulkSeqMulLM a ha f‖ ≤ ‖f‖ := by
  have h2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hh := (bulkSeqSquare_summable (bulkSeqMulLM a ha f)).tsum_le_tsum
    (fun k => by
      rw [bulkSeqMulLM_apply, norm_mul]
      have h := mul_le_mul_of_nonneg_right (ha k) (norm_nonneg (f k))
      nlinarith [mul_nonneg (norm_nonneg (a k)) (norm_nonneg (f k)), norm_nonneg (f k)])
    (bulkSeqSquare_summable f)
  have he (g : BulkSeqL2) : ‖g‖^2 = ∑' k, ‖g k‖^2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using lp.norm_rpow_eq_tsum h2 g
  rw [← he, ← he] at hh
  nlinarith [norm_nonneg (bulkSeqMulLM a ha f), norm_nonneg f]

noncomputable def bulkSeqMul (a : ℕ → ℂ) (ha : ∀ k, ‖a k‖ ≤ 1) :
    BulkSeqL2 →L[ℂ] BulkSeqL2 :=
  (bulkSeqMulLM a ha).mkContinuous 1 (by simpa using bulkSeqMul_contraction a ha)

private lemma bulkLpMul_mem (a : ℝ → ℂ) (hm : Measurable a) (ha : ∀ p, ‖a p‖ ≤ 1) (f : BulkL2) :
    MemLp (fun p => a p * f p) 2 volume := by
  refine (Lp.memLp f).mono (hm.aestronglyMeasurable.mul (Lp.memLp f).aestronglyMeasurable) ?_
  filter_upwards [] with p
  simpa [norm_mul] using mul_le_mul_of_nonneg_right (ha p) (norm_nonneg (f p))

noncomputable def bulkLpMulLM (a : ℝ → ℂ) (hm : Measurable a) (ha : ∀ p, ‖a p‖ ≤ 1) :
    BulkL2 →ₗ[ℂ] BulkL2 where
  toFun f := (bulkLpMul_mem a hm ha f).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(bulkLpMul_mem a hm ha (f+g)).coeFn_toLp,
      (bulkLpMul_mem a hm ha f).coeFn_toLp, (bulkLpMul_mem a hm ha g).coeFn_toLp,
      Lp.coeFn_add f g,
      Lp.coeFn_add ((bulkLpMul_mem a hm ha f).toLp _) ((bulkLpMul_mem a hm ha g).toLp _)] with
      x hfg hf hg hx hxy
    change _ = _ at hfg hf hg
    rw [hfg,hxy,hx]
    simp [hf,hg,mul_add]
  map_smul' z f := by
    apply Lp.ext
    filter_upwards [(bulkLpMul_mem a hm ha (z • f)).coeFn_toLp,
      (bulkLpMul_mem a hm ha f).coeFn_toLp,
      Lp.coeFn_smul z f, Lp.coeFn_smul z ((bulkLpMul_mem a hm ha f).toLp _)] with x hzf hf hx hxy
    rw [RingHom.id_apply, hzf,hxy,hx]
    simp [hf, smul_eq_mul, mul_assoc,mul_left_comm,mul_comm]

lemma bulkLpMulLM_ae (a : ℝ → ℂ) (hm : Measurable a) (ha : ∀ p, ‖a p‖ ≤ 1) (f : BulkL2) :
    bulkLpMulLM a hm ha f =ᵐ[volume] (fun p => a p * f p) :=
  (bulkLpMul_mem a hm ha f).coeFn_toLp

theorem bulkLpMul_contraction (a : ℝ → ℂ) (hm : Measurable a) (ha : ∀ p, ‖a p‖ ≤ 1) (f : BulkL2) :
    ‖bulkLpMulLM a hm ha f‖ ≤ ‖f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [bulkLpMulLM_ae a hm ha f] with x hx
  rw [hx, norm_mul]
  simpa using mul_le_mul_of_nonneg_right (ha x) (norm_nonneg (f x))

noncomputable def bulkLpMul (a : ℝ → ℂ) (hm : Measurable a) (ha : ∀ p, ‖a p‖ ≤ 1) :
    BulkL2 →L[ℂ] BulkL2 :=
  (bulkLpMulLM a hm ha).mkContinuous 1 (by simpa using bulkLpMul_contraction a hm ha)

#print axioms bulkSeqMul
#print axioms bulkLpMul

end GinibreWall
