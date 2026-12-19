import GinibreEdgeCutoffTaylor

open NormedSpace MeasureTheory Filter Set
open scoped ENNReal Topology Real SchwartzMap ComplexConjugate InnerProductSpace
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 2000000

def edgeRemPlus (n : ℕ) (F : EdgeSmoothCutoff) (j : ℕ) : ℝ :=
  (edgeDen n/2) * bulkWeightDown (bulkN n) j *
    (F.funF (edgeShiftedEigen n (j+1))-F.funF (edgeShiftedEigen n j) -
      F.slope (edgeShiftedEigen n j)*edgeEigenStep n)

def edgeRemMinus (n : ℕ) (F : EdgeSmoothCutoff) (j : ℕ) : ℝ :=
  (edgeDen n/2) * bulkWeightDown (bulkN n) j *
    (F.funF (edgeShiftedEigen n j)-F.funF (edgeShiftedEigen n (j+1)) +
      F.slope (edgeShiftedEigen n (j+1))*edgeEigenStep n)

private lemma edgeWeightDown_le_two (n j : ℕ) (h : j < n+1) : bulkWeightDown (bulkN n) j ≤ 2 := by
  unfold bulkWeightDown
  have hj : (j:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ h
  have hn : 0 < bulkN n := bulkN_pos n
  have hb : 2*((j:ℝ)+1)/(bulkN n) ≤ 4 := by
    rw [div_le_iff₀ hn]
    unfold bulkN
    linarith
  exact (Real.sqrt_le_sqrt hb).trans ((Real.sqrt_le_left (by norm_num)).2 (by norm_num))

private lemma edgeRem_weight_bound (n : ℕ) (F : EdgeSmoothCutoff) (j : ℕ) (h : j < n+1)
    (r : ℝ) (hr : |r| ≤ F.lipBound * (edgeEigenStep n)^2) :
    |(edgeDen n/2) * bulkWeightDown (bulkN n) j * r| ≤ 4*F.lipBound := by
  have hP : 0 ≤ (edgeDen n/2) * bulkWeightDown (bulkN n) j :=
    mul_nonneg (div_nonneg (edgeDen_pos n).le (by norm_num)) (Real.sqrt_nonneg _)
  rw [abs_mul,abs_of_nonneg hP]
  have ha : (edgeDen n/2)*bulkWeightDown (bulkN n) j ≤ edgeDen n := by
    linarith [mul_le_mul_of_nonneg_left (edgeWeightDown_le_two n j h) (div_nonneg (edgeDen_pos n).le (by norm_num : (0:ℝ) ≤ 2))]
  calc
    _ ≤ edgeDen n * (F.lipBound*(edgeEigenStep n)^2) :=
      mul_le_mul ha hr (abs_nonneg _) (edgeDen_pos n).le
    _ = _ := by
      rw [mul_left_comm,edgeEigenStep_squared_factor]
      ring

lemma edgeRemPlus_bound (n : ℕ) (F : EdgeSmoothCutoff) (j : ℕ) :
    |edgeRemPlus n F j| ≤ 4*F.lipBound := by
  unfold edgeRemPlus
  by_cases h : j<n+1
  · apply edgeRem_weight_bound n F j h
    have hq := F.quadratic_remainder (edgeShiftedEigen n j) (edgeShiftedEigen n (j+1))
    have hD : edgeShiftedEigen n (j+1)-edgeShiftedEigen n j = edgeEigenStep n := by
      rw [edgeShiftedEigen_succ,add_sub_cancel_left]
    rw [hD,abs_of_pos (edgeEigenStep_pos n)] at hq
    exact hq
  · have h1 : 0 ≤ edgeShiftedEigen n j := le_of_not_gt (fun x => h ((edgeShiftedEigen_negative n j).1 x))
    have h2 : 0 ≤ edgeShiftedEigen n (j+1) := by rw [edgeShiftedEigen_succ]; exact add_nonneg h1 (edgeEigenStep_pos n).le
    simp [F.value_nonnegative_zero _ h1,F.value_nonnegative_zero _ h2,F.slope_nonnegative_zero _ h1,
      F.lipBound_pos.le]

lemma edgeRemMinus_bound (n : ℕ) (F : EdgeSmoothCutoff) (j : ℕ) :
    |edgeRemMinus n F j| ≤ 4*F.lipBound := by
  unfold edgeRemMinus
  by_cases h : j<n+1
  · apply edgeRem_weight_bound n F j h
    have hq := F.quadratic_remainder (edgeShiftedEigen n (j+1)) (edgeShiftedEigen n j)
    have hD : edgeShiftedEigen n j-edgeShiftedEigen n (j+1) = -edgeEigenStep n := by
      rw [edgeShiftedEigen_succ,sub_add_eq_sub_sub,sub_self,zero_sub]
    rw [hD,abs_neg,abs_of_pos (edgeEigenStep_pos n),mul_neg,sub_neg_eq_add] at hq
    exact hq
  · have h1 : 0 ≤ edgeShiftedEigen n j := le_of_not_gt (fun x => h ((edgeShiftedEigen_negative n j).1 x))
    have h2 : 0 ≤ edgeShiftedEigen n (j+1) := by rw [edgeShiftedEigen_succ]; exact add_nonneg h1 (edgeEigenStep_pos n).le
    simp [F.value_nonnegative_zero _ h1,F.value_nonnegative_zero _ h2,F.slope_nonnegative_zero _ h2,
      F.lipBound_pos.le]

def edgeBoundedSeqMul (w : ℕ → ℝ) (C : ℝ) (hC : 0 < C) (h : ∀ j, |w j| ≤ C) :
    BulkSeqL2 →L[ℂ] BulkSeqL2 :=
  C • bulkSeqMul (fun j => ((w j/C:ℝ):ℂ))
    (fun j => by rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos hC,div_le_one hC]; exact h j)

lemma edgeBoundedSeqMul_apply (w : ℕ → ℝ) (C : ℝ) (hC : 0 < C) (h : ∀ j, |w j| ≤ C)
    (x : BulkSeqL2) (j : ℕ) :
    edgeBoundedSeqMul w C hC h x j = (w j:ℂ) * x j := by
  unfold edgeBoundedSeqMul
  rw [ContinuousLinearMap.smul_apply,← IsScalarTower.algebraMap_smul ℂ,lp.coeFn_smul,Pi.smul_apply,
    smul_eq_mul]
  have hA (k : ℕ) : ‖((w k/C:ℝ):ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos hC,div_le_one hC]
    exact h k
  change (C:ℂ) * bulkSeqMulLM (fun k => ((w k/C:ℝ):ℂ)) hA x j = _
  rw [bulkSeqMulLM_apply,← mul_assoc,← Complex.ofReal_mul]
  rw [show C*(w j/C) = w j by field_simp [hC.ne']]

lemma edgeBoundedSeqMul_bound (w : ℕ → ℝ) (C : ℝ) (hC : 0 < C) (h : ∀ j, |w j| ≤ C)
    (x : BulkSeqL2) : ‖edgeBoundedSeqMul w C hC h x‖ ≤ C*‖x‖ := by
  unfold edgeBoundedSeqMul
  rw [ContinuousLinearMap.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos hC]
  have hA (k : ℕ) : ‖((w k/C:ℝ):ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos hC,div_le_one hC]
    exact h k
  exact mul_le_mul_of_nonneg_left (bulkSeqMul_contraction _ hA _) hC.le

lemma edgeDen_step_ratio (n : ℕ) :
    edgeDen n * edgeEigenStep n * edgeRatio n = 2 := by
  unfold edgeEigenStep edgeRatio edgeScale
  rw [inv_div]
  have hn := bulkN_pos n
  field_simp [hn.ne']
  rw [edgeDen_cube]

-- At each actual Hermite coefficient, the apparently large adjacent first
-- differences combine into the derivative of the fixed smooth test.
theorem edgeCritical_comm_coeff (n : ℕ) (F : EdgeSmoothCutoff) (φ : 𝓢(ℝ, ℂ)) (j : ℕ) :
    edgeSchwartzCoeff n (bulkWeightX (edgeCriticalCutSchwartz n F.funF φ)) j =
      (F.funF (edgeShiftedEigen n j):ℂ) * edgeSchwartzCoeff n (bulkWeightX φ) j +
      (2:ℂ) * (F.slope (edgeShiftedEigen n j):ℂ) * edgeSchwartzCoeff n (bulkD φ) j +
      (edgeRemPlus n F j:ℂ) * edgeSchwartzCoeff n φ (j+1) +
      (match j with
       | 0 => 0
       | i+1 => (edgeRemMinus n F i:ℂ) * edgeSchwartzCoeff n φ i) := by
  have hc (i : ℕ) : edgeSchwartzCoeff n (edgeCriticalCutSchwartz n F.funF φ) i =
      (F.funF (edgeShiftedEigen n i):ℂ)*edgeSchwartzCoeff n φ i :=
    edgeCriticalCut_coeff n _ _ F.value_nonnegative_zero i
  have hφ := edgeSchwartzCoeff_scaled_position n φ j
  have hD := edgeSchwartzCoeff_scaled_deriv n φ j
  have hs : (edgeDen n:ℂ)*(edgeEigenStep n:ℂ)*(edgeRatio n:ℂ) = 2 := by
    exact_mod_cast (edgeDen_step_ratio n)
  conv_lhs => rw [edgeSchwartzCoeff_scaled_position]
  cases j with
  | zero =>
    dsimp only [edgeForwardCoeff,edgeBackwardCoeff] at hφ hD ⊢
    simp_rw [hc]
    rw [hφ]
    unfold edgeRemPlus
    push_cast
    linear_combination ((edgeDen n:ℂ)*(edgeEigenStep n:ℂ)/2)* (F.slope (edgeShiftedEigen n 0):ℂ)*hD +
      ((F.slope (edgeShiftedEigen n 0):ℂ) * edgeSchwartzCoeff n (bulkD φ) 0)*hs
  | succ i =>
    dsimp only [edgeForwardCoeff,edgeBackwardCoeff] at hφ hD ⊢
    simp_rw [hc]
    rw [hφ]
    unfold edgeRemPlus edgeRemMinus
    push_cast
    linear_combination ((edgeDen n:ℂ)*(edgeEigenStep n:ℂ)/2)* (F.slope (edgeShiftedEigen n (i+1)):ℂ)*hD +
      ((F.slope (edgeShiftedEigen n (i+1)):ℂ) * edgeSchwartzCoeff n (bulkD φ) (i+1))*hs

#print axioms edgeCritical_comm_coeff
end
end GinibreWall
