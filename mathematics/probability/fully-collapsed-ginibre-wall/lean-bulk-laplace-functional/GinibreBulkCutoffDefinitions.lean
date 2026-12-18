import GinibreBulkResolventStrong

open MeasureTheory Filter Set Metric
open scoped ENNReal Topology

namespace GinibreWall
noncomputable section

def bulkFinR (N : ℝ) (k : ℕ) : ℝ := (1 + bulkOscEigen N k)⁻¹
def bulkLimR (y₀ p : ℝ) : ℝ := (1 + bulkEnergy y₀ p)⁻¹

theorem bulkFinR_mem (N : ℝ) (hN : 0 < N) (k : ℕ) : bulkFinR N k ∈ Icc (0:ℝ) 1 := by
  have hh : 0 ≤ bulkOscEigen N k := by unfold bulkOscEigen; positivity
  exact ⟨by unfold bulkFinR; positivity, inv_le_one_of_one_le₀ (by linarith)⟩

theorem bulkLimR_mem (y₀ p : ℝ) : bulkLimR y₀ p ∈ Icc (0:ℝ) 1 := by
  have hh : 0 ≤ bulkEnergy y₀ p := by unfold bulkEnergy; positivity
  exact ⟨by unfold bulkLimR; positivity, inv_le_one_of_one_le₀ (by linarith)⟩

def bulkThresholdFn (c r : ℝ) : ℂ := if c < r then 1 else 0

lemma bulkThresholdFn_bound (c r : ℝ) : ‖bulkThresholdFn c r‖ ≤ 1 := by
  unfold bulkThresholdFn
  split <;> simp

lemma bulkThresholdFn_meas (c y₀ : ℝ) : Measurable (fun p => bulkThresholdFn c (bulkLimR y₀ p)) := by
  unfold bulkThresholdFn bulkLimR bulkEnergy
  exact measurable_const.ite (measurableSet_lt measurable_const (by fun_prop)) measurable_const

def bulkDefFiniteCutoff (N : ℝ) (hN : 0 < N) (y₀ c : ℝ) : BulkL2 →L[ℂ] BulkL2 :=
  let B := (bulkPhysicalBasis N hN y₀).repr
  B.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((bulkSeqMul (fun k => bulkThresholdFn c (bulkFinR N k))
      (fun _ => bulkThresholdFn_bound _ _)).comp B.toContinuousLinearEquiv.toContinuousLinearMap)

def bulkDefLimitCutoff (y₀ c : ℝ) : BulkL2 →L[ℂ] BulkL2 :=
  let F := bulkFourierL2Unitary
  F.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((bulkLpMul (fun p => bulkThresholdFn c (bulkLimR y₀ p))
      (bulkThresholdFn_meas c y₀) (fun _ => bulkThresholdFn_bound _ _)).comp F.toContinuousLinearEquiv.toContinuousLinearMap)

theorem bulkDefFiniteCutoff_coeff (N : ℝ) (hN : 0 < N) (y₀ c : ℝ) (f : BulkL2) (k : ℕ) :
    (bulkPhysicalBasis N hN y₀).repr (bulkDefFiniteCutoff N hN y₀ c f) k =
      bulkThresholdFn c (bulkFinR N k) * (bulkPhysicalBasis N hN y₀).repr f k := by
  let B := (bulkPhysicalBasis N hN y₀).repr
  change B (B.symm _) k = _
  rw [B.apply_symm_apply]
  rfl

theorem bulkDefLimitCutoff_ae (y₀ c : ℝ) (f : BulkL2) :
    bulkFourierL2Unitary (bulkDefLimitCutoff y₀ c f) =ᵐ[volume]
      fun p => bulkThresholdFn c (bulkLimR y₀ p) * bulkFourierL2Unitary f p := by
  let F := bulkFourierL2Unitary
  change F (F.symm _) =ᵐ[volume] _
  rw [F.apply_symm_apply]
  exact bulkLpMulLM_ae _ (bulkThresholdFn_meas c y₀) (fun p => bulkThresholdFn_bound c (bulkLimR y₀ p)) _

theorem bulkResolventFinite_coeff (N : ℝ) (hN : 0 < N) (y₀ : ℝ) (f : BulkL2) (k : ℕ) :
    (bulkPhysicalBasis N hN y₀).repr (bulkResolventFinite N hN y₀ f) k =
      (bulkFinR N k : ℂ) * (bulkPhysicalBasis N hN y₀).repr f k := by
  let B := (bulkPhysicalBasis N hN y₀).repr
  change B (B.symm _) k = _
  rw [B.apply_symm_apply]
  rfl

theorem bulkResolventLimit_ae (y₀ : ℝ) (f : BulkL2) :
    bulkFourierL2Unitary (bulkResolventLimit y₀ f) =ᵐ[volume]
      fun p => (bulkLimR y₀ p : ℂ) * bulkFourierL2Unitary f p := by
  let F := bulkFourierL2Unitary
  change F (F.symm _) =ᵐ[volume] _
  rw [F.apply_symm_apply]
  exact bulkLpMulLM_ae _ (bulkLimitCoeff_meas y₀) (bulkLimitCoeff_bound y₀) _

theorem bulkDefFiniteCutoff_contracts (N : ℝ) (hN : 0 < N) (y₀ c : ℝ) (v : BulkL2) :
    ‖bulkDefFiniteCutoff N hN y₀ c v‖ ≤ ‖v‖ := by
  unfold bulkDefFiniteCutoff
  simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.norm_map]
  exact (bulkSeqMul_contraction _ (fun k => bulkThresholdFn_bound c (bulkFinR N k)) _).trans
    (le_of_eq (LinearIsometryEquiv.norm_map _ _))

theorem bulkDefLimitCutoff_contracts (y₀ c : ℝ) (v : BulkL2) :
    ‖bulkDefLimitCutoff y₀ c v‖ ≤ ‖v‖ := by
  unfold bulkDefLimitCutoff
  simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.norm_map]
  exact (bulkLpMul_contraction _ (bulkThresholdFn_meas c y₀)
    (fun p => bulkThresholdFn_bound c (bulkLimR y₀ p)) _).trans
    (le_of_eq (LinearIsometryEquiv.norm_map _ _))

theorem bulkCutoff_seq_norm_mono (f g : BulkSeqL2) (h : ∀ k, ‖f k‖ ≤ ‖g k‖) : ‖f‖ ≤ ‖g‖ := by
  have h2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hh (x : BulkSeqL2) : ‖x‖^2 = ∑' k, ‖x k‖^2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using lp.norm_rpow_eq_tsum h2 x
  have hs (x : BulkSeqL2) : Summable (fun k => ‖x k‖^2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp x).summable h2
  have hq := (hs f).tsum_le_tsum (g := fun k => ‖g k‖^2)
    (fun k => by nlinarith [h k, norm_nonneg (f k), norm_nonneg (g k)]) (hs g)
  rw [← hh, ← hh] at hq
  nlinarith [norm_nonneg f,norm_nonneg g]

end
end GinibreWall
