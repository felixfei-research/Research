import GinibreEdgeShift

open MeasureTheory Filter Set
open scoped ENNReal Topology Real SchwartzMap ComplexConjugate InnerProductSpace
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 1500000

lemma edgeThreshold_iff (n j : ℕ) :
    bulkOscEigen (edgeModelN n) j < edgeEnergy n ↔ j < n+1 := by
  unfold bulkOscEigen edgeModelN edgeEnergy edgeScale edgeWeight
  have hN := bulkN_pos n
  have hD := edgeDen_pos n
  simp only [div_inv_eq_mul, div_pow]
  rw [← mul_div_assoc,← mul_div_assoc,div_lt_div_iff_of_pos_right (sq_pos_of_pos hD)]
  rw [sq, ← mul_assoc, mul_lt_mul_iff_left₀ hN]
  unfold bulkN
  exact_mod_cast (show (2 * (j:ℝ) + 1 < 2 * ((n:ℝ)+1)) ↔ _ by
    constructor
    · intro hj
      by_contra h
      have hn : ((n:ℕ)+1:ℝ) ≤ j := by exact_mod_cast (Nat.le_of_not_gt h)
      push_cast at hn
      linarith
    · intro hj
      have hn : (j:ℝ) ≤ n := by exact_mod_cast (Nat.le_of_lt_succ hj)
      linarith)

lemma edgeWeightDown_scaled (n j : ℕ) :
    edgeRatio n * bulkWeightDown (edgeModelN n) j = bulkWeightDown (bulkN n) j := by
  have hN := bulkN_pos n
  have hD := edgeDen_pos n
  unfold edgeRatio bulkWeightDown edgeScale edgeModelN edgeWeight
  rw [inv_div,div_inv_eq_mul]
  have he : 2*(↑j+1:ℝ)*(bulkN n / edgeDen n ^ 2) =
      (2*(↑j+1:ℝ)/bulkN n)*((bulkN n / edgeDen n)^2) := by
    field_simp [hN.ne',hD.ne']
  rw [he, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  field_simp [hN.ne',hD.ne']

/-- The actual edge and microscopic coordinate models have the same Hermite coefficients. -/
def edgeChartUnitary (n : ℕ) : BulkL2 ≃ₗᵢ[ℂ] BulkL2 :=
  (bulkPhysicalBasis (bulkN n) (bulkN_pos n) (Real.sqrt 2)).repr.trans (edgePhysicalBasis n).repr.symm

theorem edgeChartUnitary_lower (n : ℕ) (f : BulkL2) :
    edgeLower n (edgeChartUnitary n f) =
      edgeChartUnitary n (bulkFiniteLower (bulkN n) (bulkN_pos n) (Real.sqrt 2) 2 (by norm_num) f) := by
  let B := (bulkPhysicalBasis (edgeModelN n) (edgeModelN_pos n) (edgeCenter n)).repr
  let A := (bulkPhysicalBasis (bulkN n) (bulkN_pos n) (Real.sqrt 2)).repr
  have hU (x : BulkL2) : B (edgeChartUnitary n x) = A x := by
    unfold B edgeChartUnitary
    rw [edgePhysicalBasis_eq_old]
    exact B.apply_symm_apply (A x)
  apply B.injective
  ext j
  have hcast : (edgeRatio n) • (bulkFiniteLower (edgeModelN n) (edgeModelN_pos n)
      (edgeCenter n) (edgeEnergy n) (edgeEnergy_pos n) (edgeChartUnitary n f)) =
      ((edgeRatio n : ℝ):ℂ) • (bulkFiniteLower (edgeModelN n) (edgeModelN_pos n)
      (edgeCenter n) (edgeEnergy n) (edgeEnergy_pos n) (edgeChartUnitary n f)) :=
    (IsScalarTower.algebraMap_smul ℂ _ _).symm
  unfold edgeLower
  rw [ContinuousLinearMap.smul_apply,hcast,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,hU]
  change _ * (bulkPhysicalBasis _ _ _).repr (bulkFiniteLower _ _ _ _ _ _) j =
    (bulkPhysicalBasis _ _ _).repr (bulkFiniteLower _ _ _ _ _ _) j
  rw [bulkFiniteLower_coeff,bulkFiniteLower_coeff]
  have hj : bulkOscEigen (bulkN n) (j+1) < 2 ↔ j+1 < n+1 := by
    unfold bulkOscEigen
    rw [div_lt_iff₀ (bulkN_pos n)]
    unfold bulkN
    constructor
    · intro h
      by_contra h'
      push_neg at h'
      have hh : (n:ℝ)+1 ≤ ((j+1:ℕ):ℝ) := by exact_mod_cast h'
      linarith
    · intro h
      have hh : ((j+1:ℕ):ℝ) ≤ n := by exact_mod_cast (Nat.le_of_lt_succ h)
      linarith
  by_cases h : j+1 < n+1
  · simp only [if_pos ((edgeThreshold_iff n (j+1)).2 h),if_pos (hj.2 h)]
    change _ * (_ * B (edgeChartUnitary n f) (j+1)) = _ * A f (j+1)
    rw [hU,← mul_assoc,← Complex.ofReal_mul,edgeWeightDown_scaled]
  · simp only [if_neg (mt (edgeThreshold_iff n (j+1)).1 h),if_neg (mt hj.1 h),mul_zero]

#print axioms edgeChartUnitary_lower
end
end GinibreWall
