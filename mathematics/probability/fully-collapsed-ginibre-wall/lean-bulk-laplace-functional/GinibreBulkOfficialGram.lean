import GinibreBulkFiniteColumns
import GinibreBulkKernelBounds

open MeasureTheory Filter Set Matrix
open scoped SchwartzMap ENNReal InnerProductSpace ComplexConjugate Topology Real
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 1800000

lemma bulkFiniteEmbedding_inner (n : ℕ) (y₀ : ℝ) (u v : Fin (n+1) → ℂ) :
    ⟪bulkFiniteEmbedding n y₀ u,bulkFiniteEmbedding n y₀ v⟫_ℂ =
      ∑ i, star (u i)*v i := by
  let B := bulkPhysicalBasis (bulkN n) (bulkN_pos n) y₀
  have hB := B.orthonormal
  change ⟪∑ i : Fin (n+1), u i • B i.val,∑ i : Fin (n+1), v i • B i.val⟫_ℂ = _
  rw [sum_inner]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_smul_left,inner_sum]
  rw [Finset.sum_eq_single i]
  · rw [inner_smul_right]
    simp [orthonormal_iff_ite.mp hB]
  · intro j _ hji
    rw [inner_smul_right,hB.inner_eq_zero (fun hij => hji (Fin.ext hij).symm),mul_zero]
  · simp

lemma bulkFiniteTranslation_basis_inner (n : ℕ) (y₀ u : ℝ) (i j : Fin (n+1)) :
    ⟪bulkFiniteTranslation (bulkN n) (bulkN_pos n) y₀ 2 (by norm_num) u
          (bulkPhysicalBasis (bulkN n) (bulkN_pos n) y₀ i.val),
      bulkFiniteTranslation (bulkN n) (bulkN_pos n) y₀ 2 (by norm_num) u
          (bulkPhysicalBasis (bulkN n) (bulkN_pos n) y₀ j.val)⟫_ℂ =
       ((poly (n+1) (coeff u)).conjTranspose * poly (n+1) (coeff u)) i j := by
  rw [← bulkFiniteEmbedding_unit n y₀ i,← bulkFiniteEmbedding_unit n y₀ j,
    bulkFiniteTranslation_embedding,bulkFiniteTranslation_embedding,bulkFiniteEmbedding_inner]
  simp only [Matrix.mulVec_single_one,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.col_apply]

theorem bulk_actual_official_gram_entry (n : ℕ) (y₀ a : ℝ) (i j : Fin (n+1)) :
    ⟪bulkPhysicalBasis (bulkN n) (bulkN_pos n) y₀ i.val,
      bulkFiniteGram (bulkN n) (bulkN_pos n) y₀ 2 (by norm_num) a
          (bulkPhysicalBasis (bulkN n) (bulkN_pos n) y₀ j.val)⟫_ℂ =
      wallGramExp (n+1) (bulkN n) a i j := by
  rw [bulkFiniteGram_inner_formula]
  simp_rw [bulkFiniteTranslation_basis_inner]
  have hm : (↑(n+1):ℝ) = bulkN n := by unfold bulkN; push_cast; rfl
  have hG := wallGramExp_matrix (n+1) (by omega) a
  rw [hm] at hG
  rw [hG]
  rw [Measure.restrict_congr_set (Ioi_ae_eq_Ici : Ioi (0:ℝ) =ᵐ[volume] Ici 0)]

#print axioms bulk_actual_official_gram_entry
end
end GinibreWall
