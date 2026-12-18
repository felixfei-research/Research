import GinibreBulkOfficialGram
import GinibreBulkFiniteKernel

open MeasureTheory Set Filter Matrix
open scoped SchwartzMap ENNReal InnerProductSpace ComplexConjugate Topology Real Matrix
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 1700000

def bulkOfficialPhi (n : ℕ) (y₀ a u v : ℝ) (i : Fin (n+1)) : ℂ :=
  (((bulkFactor n a u * (Real.sqrt (bulkN n))⁻¹ : ℝ)):ℂ) *
    shiftedMode (bulkN n) i.val u (bulkChart (bulkN n) y₀ v)

def bulkOfficialGram (n : ℕ) (y₀ a : ℝ) : BulkEnd :=
  bulkFiniteGram (bulkN n) (bulkN_pos n) y₀ 2 (by norm_num) a

lemma bulkOfficialGram_swap (n : ℕ) (y₀ a : ℝ) (x y : BulkL2) :
    ⟪x,bulkOfficialGram n y₀ a y⟫_ℂ = ⟪bulkOfficialGram n y₀ a x,y⟫_ℂ := by
  conv_rhs => rw [← inner_conj_symm (bulkOfficialGram n y₀ a x) y]
  unfold bulkOfficialGram
  rw [bulkFiniteGram_inner_formula, bulkFiniteGram_inner_formula]
  change _ = starRingEnd ℂ _
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards [] with t
  rw [map_mul,Complex.conj_ofReal]
  congr 1
  exact (inner_conj_symm _ _).symm

lemma bulkOfficialGram_isUnit (n : ℕ) (y₀ a : ℝ) : IsUnit (bulkOfficialGram n y₀ a) := by
  apply bulkCoercive_isUnit _ (bulkPositiveBound a 2) (Real.exp_pos _)
  intro x
  apply bulkFiniteGram_coercive _ _ _ _ (by norm_num)
  unfold bulkN
  have hn : 0 ≤ (n:ℝ) := by positivity
  linarith

lemma bulkOfficialGram_tail_basis (n : ℕ) (y₀ a : ℝ) (j : ℕ) (hj : ¬ j<n+1) :
    bulkOfficialGram n y₀ a (bulkPhysicalBasis (bulkN n) (bulkN_pos n) y₀ j) =
      (∫ u in Ioi (0:ℝ), Real.exp (-2*a*u-u^2/bulkN n)) •
        bulkPhysicalBasis (bulkN n) (bulkN_pos n) y₀ j := by
  let v := bulkPhysicalBasis (bulkN n) (bulkN_pos n) y₀ j
  have ho : bulkPN n y₀ (bulkBandThreshold 2) v = 0 := by
    apply (bulkPhysicalBasis (bulkN n) (bulkN_pos n) y₀).repr.injective
    ext i
    change bulkBN n y₀ _ i = bulkBN n y₀ _ i
    rw [bulk_actual_first_n_projection, map_zero]
    by_cases hi : i < n+1
    · simp [v,hi,bulkPhysicalBasis_coeff_self,show i ≠ j by omega]
    · simp [hi]
  have ht := bulkFiniteGram_complement (bulkN n) (bulkN_pos n) y₀ 2 (by norm_num) a v
  change bulkOfficialGram n y₀ a (v - bulkPN n y₀ (bulkBandThreshold 2) v) =
    (∫ u in Ioi (0:ℝ), Real.exp (-2*a*u-u^2/bulkN n)) • (v - bulkPN n y₀ (bulkBandThreshold 2) v) at ht
  simpa [ho,bulkOfficialGram] using ht

lemma bulkOfficialGram_embedding (n : ℕ) (y₀ a : ℝ) (c : Fin (n+1) → ℂ) :
    bulkOfficialGram n y₀ a (bulkFiniteEmbedding n y₀ c) =
      bulkFiniteEmbedding n y₀ ((wallGramExp (n+1) (bulkN n) a).mulVec c) := by
  let B := bulkPhysicalBasis (bulkN n) (bulkN_pos n) y₀
  let G := bulkOfficialGram n y₀ a
  apply B.repr.injective
  ext j
  change bulkBN n y₀ (G (bulkFiniteEmbedding n y₀ c)) j = bulkBN n y₀ _ j
  rw [bulkFiniteEmbedding_coeff]
  change B.repr (G (bulkFiniteEmbedding n y₀ c)) j = _
  rw [HilbertBasis.repr_apply_apply]
  by_cases hj : j < n+1
  · rw [dif_pos hj]
    change ⟪B j, G (∑ i : Fin (n+1), c i • B i.val)⟫_ℂ = _
    simp only [map_sum,map_smul,inner_sum,inner_smul_right,Matrix.mulVec,dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_comm]
    congr 1
    exact bulk_actual_official_gram_entry n y₀ a ⟨j,hj⟩ i
  · rw [dif_neg hj,bulkOfficialGram_swap,bulkOfficialGram_tail_basis _ _ _ _ hj,
      RCLike.real_smul_eq_coe_smul (K := ℂ),inner_smul_left]
    have hO := bulkFiniteEmbedding_coeff n y₀ c j
    change B.repr (bulkFiniteEmbedding n y₀ c) j = _ at hO
    rw [HilbertBasis.repr_apply_apply,dif_neg hj] at hO
    rw [hO,mul_zero]

lemma bulkFiniteEmbedding_injective (n : ℕ) (y₀ : ℝ) :
    Function.Injective (bulkFiniteEmbedding n y₀) := by
  intro c d h
  funext i
  have he := congrArg (fun (z : BulkL2) => bulkBN n y₀ z i.val) h
  simpa only [bulkFiniteEmbedding_coeff,dif_pos i.isLt] using he

lemma bulkOfficialMatrix_isUnit (n : ℕ) (y₀ a : ℝ) :
    IsUnit (wallGramExp (n+1) (bulkN n) a) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro c d h
  have he := congrArg (bulkFiniteEmbedding n y₀) h
  simp_rw [← bulkOfficialGram_embedding] at he
  apply bulkFiniteEmbedding_injective n y₀
  have hu := bulkOfficialGram_isUnit n y₀ a
  let G := bulkOfficialGram n y₀ a
  have hi (f : BulkL2) : Ring.inverse G (G f) = f := by
    rw [← ContinuousLinearMap.mul_apply,Ring.inverse_mul_cancel G hu,ContinuousLinearMap.one_apply]
  have hx := congrArg (fun f : BulkL2 => Ring.inverse G f) he
  change Ring.inverse G (G (bulkFiniteEmbedding n y₀ c)) = Ring.inverse G (G (bulkFiniteEmbedding n y₀ d)) at hx
  simpa only [hi] using hx

lemma bulkOfficialGram_inverse_embedding (n : ℕ) (y₀ a : ℝ) (c : Fin (n+1) → ℂ) :
    Ring.inverse (bulkOfficialGram n y₀ a) (bulkFiniteEmbedding n y₀ c) =
      bulkFiniteEmbedding n y₀ (((wallGramExp (n+1) (bulkN n) a)⁻¹).mulVec c) := by
  let W := wallGramExp (n+1) (bulkN n) a
  let G := bulkOfficialGram n y₀ a
  have hu := bulkOfficialGram_isUnit n y₀ a
  have hW := bulkOfficialMatrix_isUnit n y₀ a
  have h : G (bulkFiniteEmbedding n y₀ (W⁻¹.mulVec c)) = bulkFiniteEmbedding n y₀ c := by
    rw [bulkOfficialGram_embedding,Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hW),Matrix.one_mulVec]
  change Ring.inverse G _ = _
  calc
    Ring.inverse G _ = Ring.inverse G (G (bulkFiniteEmbedding n y₀ (W⁻¹.mulVec c))) :=
      congrArg (fun f : BulkL2 => Ring.inverse G f) h.symm
    _ = _ := by rw [← ContinuousLinearMap.mul_apply,Ring.inverse_mul_cancel G hu,ContinuousLinearMap.one_apply]

lemma bulkWeightedEval_coordinate (n : ℕ) (y₀ a u v : ℝ) (j : Fin (n+1)) :
    bulkBN n y₀ (bulkWeightedEval n y₀ a u v) j.val = star (bulkOfficialPhi n y₀ a u v j) := by
  change (bulkPhysicalBasis (bulkN n) (bulkN_pos n) y₀).repr _ _ = _
  rw [HilbertBasis.repr_apply_apply,← inner_conj_symm]
  unfold bulkWeightedEval bulkOfficialPhi
  rw [inner_smul_left,bulk_actual_finite_column_mode]
  apply congrArg (starRingEnd ℂ)
  rw [Complex.conj_ofReal, Complex.ofReal_mul]
  ring

lemma bulkWeightedEval_tail_coeff (n : ℕ) (y₀ a u v : ℝ) (j : ℕ) (hj : ¬j<n+1) :
    bulkBN n y₀ (bulkWeightedEval n y₀ a u v) j = 0 := by
  let b := bulkPhysicalBasis (bulkN n) (bulkN_pos n) y₀
  let G := bulkFiniteTranslation (bulkN n) (bulkN_pos n) y₀ 2 (by norm_num) u
  change b.repr _ _ = _
  rw [HilbertBasis.repr_apply_apply,← inner_conj_symm]
  unfold bulkWeightedEval bulkFiniteEval
  rw [inner_smul_left,← bulkFiniteTranslation_adjoint,ContinuousLinearMap.adjoint_inner_left]
  have ho : bulkPN n y₀ (bulkBandThreshold 2) (b j) = 0 := by
    apply b.repr.injective
    ext i
    change bulkBN n y₀ _ i = bulkBN n y₀ _ i
    rw [bulk_actual_first_n_projection,map_zero]
    by_cases hi : i < n+1
    · simp [hi,b,bulkPhysicalBasis_coeff_self,show i ≠ j by omega]
    · simp [hi]
  have hz : G (b j) = b j := by
    unfold G bulkFiniteTranslation
    apply bulkExp_fixes_if_annihilates
    rw [ContinuousLinearMap.smul_apply]
    have hh := bulkFiniteLower_complement_zero (bulkN n) (bulkN_pos n) y₀ 2 (by norm_num) (b j)
    change bulkFiniteLower (bulkN n) (bulkN_pos n) y₀ 2 (by norm_num)
      (b j - bulkPN n y₀ (bulkBandThreshold 2) (b j)) = 0 at hh
    rw [ho,sub_zero] at hh
    rw [hh,smul_zero]
  change star (_ * ⟪bulkRawEvaluationVector n y₀ v,G (b j)⟫_ℂ) = _
  rw [hz,bulkRawEvaluationVector_apply]
  unfold bulkFiniteSchwartz
  have hsum : (∑ i ∈ Finset.range (n+1), bulkBN n y₀ (b j) i •
      bulkPhysicalSchwartz (bulkN n) (bulkN_pos n) y₀ i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [bulkPhysicalBasis_coeff_self,if_neg]
    · exact zero_smul _ _
    · intro h
      exact hj (h ▸ Finset.mem_range.mp hi)
  rw [hsum]
  simp

theorem bulkWeightedEval_as_columns (n : ℕ) (y₀ a u v : ℝ) :
    bulkWeightedEval n y₀ a u v =
      bulkFiniteEmbedding n y₀ (fun j => star (bulkOfficialPhi n y₀ a u v j)) := by
  apply (bulkPhysicalBasis (bulkN n) (bulkN_pos n) y₀).repr.injective
  ext j
  change bulkBN n y₀ _ j = bulkBN n y₀ _ j
  rw [bulkFiniteEmbedding_coeff]
  by_cases hj : j<n+1
  · rw [dif_pos hj]
    exact bulkWeightedEval_coordinate n y₀ a u v ⟨j,hj⟩
  · rw [dif_neg hj,bulkWeightedEval_tail_coeff n y₀ a u v j hj]

theorem bulk_actual_official_kernel (n : ℕ) (y₀ a u v u' v' : ℝ) :
    bulkKernelFinite n y₀ a u v u' v' =
      ∑ i, bulkOfficialPhi n y₀ a u v i *
        (((wallGramExp (n+1) (bulkN n) a)⁻¹).mulVec
          (fun j => star (bulkOfficialPhi n y₀ a u' v' j))) i := by
  rw [bulkKernelFinite_pairing]
  change ⟪bulkWeightedEval n y₀ a u v,
    Ring.inverse (bulkOfficialGram n y₀ a) (bulkWeightedEval n y₀ a u' v')⟫_ℂ = _
  rw [bulkWeightedEval_as_columns,bulkWeightedEval_as_columns,bulkOfficialGram_inverse_embedding,
    bulkFiniteEmbedding_inner]
  simp only [star_star]

#print axioms bulk_actual_official_kernel
end
end GinibreWall
