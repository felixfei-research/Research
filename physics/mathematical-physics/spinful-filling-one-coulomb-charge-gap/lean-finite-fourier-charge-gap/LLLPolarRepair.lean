import LLLDetectorTail
import Mathlib.LinearAlgebra.Matrix.PosDef

open scoped BigOperators
namespace LLLCharge
noncomputable section

theorem gram_eigenvalues_near_one {J : ℕ} (A : Matrix (Fin J) (Fin J) ℂ)
    (hA : A.IsHermitian) {ε : ℝ} (he : 0≤ε)
    (h : ∀ x : Fin J → ℂ, (∑ i, ‖((A-1).mulVec x) i‖^2) ≤
      ε^2*(∑ i, ‖x i‖^2)) :
    ∀ k : Fin J, |hA.eigenvalues k-1| ≤ ε := by
  intro k
  let v : Fin J → ℂ := hA.eigenvectorBasis k
  have hv : v ≠ 0 := hA.eigenvectorBasis.orthonormal.ne_zero k
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! HH
    apply hv
    funext i
    exact HH i
  have HS : 0 < ∑ i, ‖v i‖^2 := Finset.sum_pos'
    (fun i _ => sq_nonneg _) ⟨i,Finset.mem_univ _,pow_pos (norm_pos_iff.mpr hi) _⟩
  have Ev : (A-1).mulVec v = fun i => ((hA.eigenvalues k : ℂ)-1)*v i := by
    rw [Matrix.sub_mulVec,Matrix.one_mulVec]
    have H := hA.mulVec_eigenvectorBasis k
    change A.mulVec v = _ at H
    rw [H]
    funext i
    simp [sub_mul,v]
  have H := h v
  rw [Ev] at H
  simp only [norm_mul,mul_pow,← Finset.mul_sum,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs] at H
  have hh := le_of_mul_le_mul_right H HS
  have hne : 0≤|hA.eigenvalues k-1| := abs_nonneg _
  nlinarith [mul_nonneg he hne]

/-- Exact finite polar correction, using the genuine Hermitian
Gram matrix and its audited positive eigenvalues. -/
theorem exists_isometric_gram_repair {m n : ℕ} (U : Matrix (Fin m) (Fin n) ℂ)
    (hG : (U.conjTranspose*U).IsHermitian)
    (hp : ∀ i, 0<hG.eigenvalues i) :
    ∃ V : Matrix (Fin m) (Fin n) ℂ, V.conjTranspose*V=1 ∧
      V = U*(hG.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
        Matrix.diagonal (fun i => ((Real.sqrt (hG.eigenvalues i) : ℂ)⁻¹)) := by
  let Q : Matrix (Fin n) (Fin n) ℂ := hG.eigenvectorUnitary
  let D : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.diagonal (fun i => ((Real.sqrt (hG.eigenvalues i) : ℂ)⁻¹))
  refine ⟨U*Q*D, ?_, rfl⟩
  have hD : D.conjTranspose=D := by
    ext i j
    by_cases hij : i=j
    · subst j
      simp [D,Matrix.conjTranspose_apply]
    · simp [D,Matrix.conjTranspose_apply,Matrix.diagonal_apply,hij,Ne.symm hij]
  have hdiag : Q.conjTranspose*(U.conjTranspose*U)*Q =
      Matrix.diagonal (fun i => (hG.eigenvalues i : ℂ)) := by
    have H := hG.star_mul_self_mul_eq_diagonal
    exact H
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,hD]
  calc
    _ = D * (Q.conjTranspose*(U.conjTranspose*U)*Q)*D := by simp [Matrix.mul_assoc]
    _ = _ := by
      rw [hdiag]
      dsimp [D]
      rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i=j
      · subst j
        simp only [Matrix.diagonal_apply_eq,Pi.mul_apply,Matrix.one_apply_eq]
        have hz : (Real.sqrt (hG.eigenvalues i) : ℂ) ≠ 0 :=
          by exact_mod_cast (Real.sqrt_pos.2 (hp i)).ne'
        have H := Real.sq_sqrt (hp i).le
        have HH : (Real.sqrt (hG.eigenvalues i) : ℂ)^2 = (hG.eigenvalues i : ℂ) :=
          by exact_mod_cast H
        rw [← HH]
        field_simp
      · simp [Matrix.diagonal_apply,Matrix.one_apply,hij]

#print axioms gram_eigenvalues_near_one
#print axioms exists_isometric_gram_repair
end
end LLLCharge
