import LLLShiftErrorTransfer
open scoped BigOperators
namespace LLLCharge
noncomputable section
theorem repaired_comparator_trace_upper {m J : ℕ} (hJM : J≤m+1) {r : ℝ}
    (hr : 0≤r) (hr' : r<1) (V : Matrix (Fin (m+1)) (Fin J) ℂ) (hV : V.conjTranspose*V=1) :
    ‖(repairedComparator r V).trace‖ ≤ (1-r)⁻¹ := by
  obtain ⟨W,hW,hW',E⟩ := repairedComparator_conjugation hJM r V hV
  rw [E,Matrix.trace_mul_comm,← Matrix.mul_assoc,hW',Matrix.one_mul]
  unfold weightedDiagonal
  rw [Matrix.trace_diagonal,← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs]
  have Hpos (j : Fin (m+1)) : 0≤occupationWeight r J j := by
    unfold occupationWeight
    split <;> positivity
  rw [abs_of_nonneg (Finset.sum_nonneg (fun j _ => Hpos j))]
  let S := hasSum_geometric_of_lt_one hr hr'
  rw [← S.tsum_eq]
  have H := S.summable.sum_le_tsum (Finset.range (m+1)) (fun k _ => pow_nonneg hr k)
  refine le_trans ?_ H
  rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ => r^k)]
  exact Finset.sum_le_sum (fun j _ => by
    unfold occupationWeight
    split
    · rfl
    · positivity)
#print axioms repaired_comparator_trace_upper
end
end LLLCharge
