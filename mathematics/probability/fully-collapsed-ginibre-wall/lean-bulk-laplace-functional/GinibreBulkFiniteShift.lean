import GinibreBulkSeqShifts

open MeasureTheory Filter Set
open scoped ENNReal SchwartzMap ComplexConjugate InnerProductSpace Real

namespace GinibreWall
noncomputable section

def bulkShiftWeight (N e : ℝ) (j : ℕ) : ℂ :=
  if bulkOscEigen N (j+1) < e then ((bulkWeightDown N j/Real.sqrt e : ℝ) : ℂ) else 0

lemma bulkShiftWeight_bound (N : ℝ) (hN : 0 < N) (e : ℝ) (he : 0 < e) (j : ℕ) :
    ‖bulkShiftWeight N e j‖ ≤ 1 := by
  unfold bulkShiftWeight
  split
  next h =>
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by unfold bulkWeightDown; positivity),
      div_le_iff₀ (Real.sqrt_pos.2 he),one_mul]
    unfold bulkWeightDown
    apply Real.sqrt_le_sqrt
    unfold bulkOscEigen at h
    have hh : (0:ℝ) < 1/N := by positivity
    push_cast at h
    rw [add_div] at h
    linarith
  next => simp

def bulkFiniteLower (N : ℝ) (hN : 0 < N) (y₀ e : ℝ) (he : 0 < e) : BulkL2 →L[ℂ] BulkL2 :=
  let B := (bulkPhysicalBasis N hN y₀).repr
  (Real.sqrt e : ℝ) • B.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((bulkSeqMul (bulkShiftWeight N e) (bulkShiftWeight_bound N hN e he)).comp
      (bulkSeqDown.comp B.toContinuousLinearEquiv.toContinuousLinearMap))

def bulkFiniteRaise (N : ℝ) (hN : 0 < N) (y₀ e : ℝ) (he : 0 < e) : BulkL2 →L[ℂ] BulkL2 :=
  let B := (bulkPhysicalBasis N hN y₀).repr
  (Real.sqrt e : ℝ) • B.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (bulkSeqUp.comp ((bulkSeqMul (bulkShiftWeight N e) (bulkShiftWeight_bound N hN e he)).comp
      B.toContinuousLinearEquiv.toContinuousLinearMap))

lemma bulkFiniteLower_bound (N : ℝ) (hN : 0 < N) (y₀ e : ℝ) (he : 0 < e) (f : BulkL2) :
    ‖bulkFiniteLower N hN y₀ e he f‖ ≤ Real.sqrt e * ‖f‖ := by
  unfold bulkFiniteLower
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, norm_smul,
    Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _), ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv,LinearIsometryEquiv.norm_map]
  gcongr
  exact (bulkSeqMul_contraction _ (bulkShiftWeight_bound N hN e he) _).trans
    ((bulkSeqDown_bound _).trans (le_of_eq (LinearIsometryEquiv.norm_map _ _)))

lemma bulkFiniteRaise_bound (N : ℝ) (hN : 0 < N) (y₀ e : ℝ) (he : 0 < e) (f : BulkL2) :
    ‖bulkFiniteRaise N hN y₀ e he f‖ ≤ Real.sqrt e * ‖f‖ := by
  unfold bulkFiniteRaise
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, norm_smul,
    Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _), ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv,LinearIsometryEquiv.norm_map]
  gcongr
  change ‖bulkSeqUpLM (bulkSeqMulLM _ (bulkShiftWeight_bound N hN e he) _)‖ ≤ _
  rw [bulkSeqUp_norm]
  exact (bulkSeqMul_contraction _ (bulkShiftWeight_bound N hN e he) _).trans
    (le_of_eq (LinearIsometryEquiv.norm_map _ _))

lemma bulkFiniteLower_coeff (N : ℝ) (hN : 0 < N) (y₀ e : ℝ) (he : 0 < e)
    (f : BulkL2) (j : ℕ) :
    (bulkPhysicalBasis N hN y₀).repr (bulkFiniteLower N hN y₀ e he f) j =
      if bulkOscEigen N (j+1) < e then
        (bulkWeightDown N j : ℂ) * (bulkPhysicalBasis N hN y₀).repr f (j+1) else 0 := by
  let B := (bulkPhysicalBasis N hN y₀).repr
  have hc : bulkFiniteLower N hN y₀ e he f =
      ((Real.sqrt e : ℝ) : ℂ) • B.symm (bulkSeqMul (bulkShiftWeight N e)
        (bulkShiftWeight_bound N hN e he) (bulkSeqDown (B f))) := by
    unfold bulkFiniteLower
    simp [B,← IsScalarTower.algebraMap_smul ℂ]
  rw [hc]
  change B (((Real.sqrt e : ℝ):ℂ) • B.symm _) j = _
  rw [map_smul,B.apply_symm_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  change (Real.sqrt e : ℂ) * (bulkShiftWeight N e j * B f (j+1)) = _
  unfold bulkShiftWeight
  split
  next h =>
    rw [← mul_assoc,← Complex.ofReal_mul, mul_div_cancel₀ _ (Real.sqrt_pos.2 he).ne']
  next => simp

lemma bulkFiniteRaise_coeff_zero (N : ℝ) (hN : 0 < N) (y₀ e : ℝ) (he : 0 < e) (f : BulkL2) :
    (bulkPhysicalBasis N hN y₀).repr (bulkFiniteRaise N hN y₀ e he f) 0 = 0 := by
  let B := (bulkPhysicalBasis N hN y₀).repr
  have hc : bulkFiniteRaise N hN y₀ e he f =
      ((Real.sqrt e : ℝ) : ℂ) • B.symm (bulkSeqUp (bulkSeqMul (bulkShiftWeight N e)
        (bulkShiftWeight_bound N hN e he) (B f))) := by
    unfold bulkFiniteRaise
    simp [B,← IsScalarTower.algebraMap_smul ℂ]
  rw [hc]
  change B (((Real.sqrt e : ℝ):ℂ) • B.symm _) 0 = _
  rw [map_smul,B.apply_symm_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  change (Real.sqrt e : ℂ) * 0 = _
  simp

lemma bulkFiniteRaise_coeff_succ (N : ℝ) (hN : 0 < N) (y₀ e : ℝ) (he : 0 < e)
    (f : BulkL2) (j : ℕ) :
    (bulkPhysicalBasis N hN y₀).repr (bulkFiniteRaise N hN y₀ e he f) (j+1) =
      if bulkOscEigen N (j+1) < e then
        (bulkWeightDown N j : ℂ) * (bulkPhysicalBasis N hN y₀).repr f j else 0 := by
  let B := (bulkPhysicalBasis N hN y₀).repr
  have hc : bulkFiniteRaise N hN y₀ e he f =
      ((Real.sqrt e : ℝ) : ℂ) • B.symm (bulkSeqUp (bulkSeqMul (bulkShiftWeight N e)
        (bulkShiftWeight_bound N hN e he) (B f))) := by
    unfold bulkFiniteRaise
    simp [B,← IsScalarTower.algebraMap_smul ℂ]
  rw [hc]
  change B (((Real.sqrt e : ℝ):ℂ) • B.symm _) (j+1) = _
  rw [map_smul,B.apply_symm_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  change (Real.sqrt e : ℂ) * (bulkShiftWeight N e j * B f j) = _
  unfold bulkShiftWeight
  split
  next h =>
    rw [← mul_assoc,← Complex.ofReal_mul, mul_div_cancel₀ _ (Real.sqrt_pos.2 he).ne']
  next => simp

#print axioms bulkFiniteLower_coeff
#print axioms bulkFiniteRaise_coeff_succ

end
end GinibreWall
