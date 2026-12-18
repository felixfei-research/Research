import LLLFrameCompletion
open scoped BigOperators
namespace LLLCharge
noncomputable section

def repairedComparator {m J : ℕ} (r : ℝ) (V : Matrix (Fin (m+1)) (Fin J) ℂ) :=
  V * Matrix.diagonal (fun j => ((r:ℂ)^j.val)) * V.conjTranspose

theorem repairedComparator_conjugation {m J : ℕ} (hJM : J≤m+1)
    (r : ℝ) (V : Matrix (Fin (m+1)) (Fin J) ℂ) (hV : V.conjTranspose*V=1) :
    ∃ W : Matrix (Fin (m+1)) (Fin (m+1)) ℂ, W*W.conjTranspose=1 ∧ W.conjTranspose*W=1 ∧
      repairedComparator r V = W*weightedDiagonal m r J*W.conjTranspose := by
  classical
  obtain ⟨W,hW',hW,hcols⟩ := complete_orthonormal_columns hJM V hV
  refine ⟨W,hW,hW',?_⟩
  ext x y
  unfold repairedComparator weightedDiagonal
  rw [Matrix.mul_apply,Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.conjTranspose_apply]
  let E : Fin J ↪ Fin (m+1) := ⟨Fin.castLE hJM,Fin.castLE_injective hJM⟩
  have hdom : (Finset.univ.map E : Finset (Fin (m+1))) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hdom]
  · rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro j _
    change _ = W x (Fin.castLE hJM j) * (occupationWeight r J (Fin.castLE hJM j):ℂ) *
      star (W y (Fin.castLE hJM j))
    rw [hcols,hcols]
    simp [occupationWeight,j.isLt]
  · intro j _ hj
    have h : ¬ j.val<J := by
      intro hj'
      apply hj
      exact Finset.mem_map.mpr ⟨⟨j.val,hj'⟩,Finset.mem_univ _,Fin.ext rfl⟩
    simp [occupationWeight,h]

theorem repairedComparator_sq_trace {m J : ℕ}
    (hJM : J≤m+1) (hJ : 0<J) (r : ℝ) (V : Matrix (Fin (m+1)) (Fin J) ℂ)
    (hV : V.conjTranspose*V=1) :
    ∃ t : ℝ, 1≤t ∧ (repairedComparator r V * repairedComparator r V).trace = (t:ℂ) := by
  obtain ⟨W,hW,hW',E⟩ := repairedComparator_conjugation hJM r V hV
  let D := weightedDiagonal m r J
  have H : (W*D*W.conjTranspose)*(W*D*W.conjTranspose)=W*(D*D)*W.conjTranspose := by
    calc
      _ = W*D*(W.conjTranspose*W)*D*W.conjTranspose := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hW',Matrix.mul_one,Matrix.mul_assoc W]
  rw [E, H, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hW', Matrix.one_mul, weightedDiagonal_sq]
  unfold weightedDiagonal
  rw [Matrix.trace_diagonal,← Complex.ofReal_sum]
  refine ⟨_,?_ ,rfl⟩
  have he : occupationWeight (r^2) J (0 : Fin (m+1)) = 1 := by simp [occupationWeight,hJ]
  rw [← he]
  exact Finset.single_le_sum (fun j _ => by
    unfold occupationWeight
    split <;> positivity) (Finset.mem_univ _)

theorem repairedComparator_actual_sector_lower {m J : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (hJM : J≤m+1) (hJ : 0<J) {r : ℝ} (hr : 0<r) (hr' : r<1/2)
    (V : Matrix (Fin (m+1)) (Fin J) ℂ) (hV : V.conjTranspose*V=1)
    {ψ : (I → spinOrb m) → ℂ} (hψ : Antisymmetric ψ) (hn : (∑ x, ‖ψ x‖^2)=1) :
    ((m:ℝ)+1)*|((Fintype.card I:ℕ):ℝ)-((m:ℝ)+1)| ≤
      occupationConst r * ∑ g : Fin (m+1) × Fin (m+1), ∑ x,
        ‖detectorShiftTerm (repairedComparator r V) ψ g x‖^2 := by
  obtain ⟨W,hW,hW',E⟩ := repairedComparator_conjugation hJM r V hV
  obtain ⟨t,ht,HT⟩ := repairedComparator_sq_trace hJM hJ r V hV
  have H := shifted_conjugate_detector_average_lower W hW hW' hψ hn J hr hr'
  change ‖(m+1:ℂ)*((W*weightedDiagonal m r J*W.conjTranspose)*
      (W*weightedDiagonal m r J*W.conjTranspose)).trace*((Fintype.card I:ℂ)-(m+1))‖ ≤ _ at H
  rw [← E,HT] at H
  have hM : ‖(m+1:ℂ)‖ = (m:ℝ)+1 := by
    rw [← Nat.cast_succ,Complex.norm_natCast,Nat.cast_succ]
  have hD : ‖(Fintype.card I:ℂ)-(m+1)‖ = |((Fintype.card I:ℕ):ℝ)-((m:ℝ)+1)| := by
    rw [← Nat.cast_succ,← Complex.ofReal_natCast,← Complex.ofReal_natCast,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,Nat.cast_succ]
  rw [norm_mul,norm_mul,hM,hD,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)] at H
  refine le_trans ?_ H
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  nlinarith only [mul_le_mul_of_nonneg_left ht (show 0≤(m:ℝ)+1 by positivity)]

#print axioms repairedComparator_actual_sector_lower
#print axioms repairedComparator_conjugation
#print axioms repairedComparator_sq_trace
end
end LLLCharge
