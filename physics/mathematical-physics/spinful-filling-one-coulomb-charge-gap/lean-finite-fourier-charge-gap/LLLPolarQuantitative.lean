import LLLActualPolar
import Mathlib.Analysis.CStarAlgebra.Matrix

open scoped BigOperators
namespace LLLCharge
noncomputable section

theorem inv_sqrt_near_one {lam ε : ℝ} (he : ε≤1/2) (h : |lam-1|≤ε) :
    |(Real.sqrt lam)⁻¹-1|≤2*ε := by
  have hlam : 1/2≤lam := by linarith [(abs_le.mp h).1]
  have hlam' : 0<lam := by linarith
  let s := Real.sqrt lam
  have hs : 0<s := Real.sqrt_pos.2 hlam'
  have hs2 : s^2=lam := Real.sq_sqrt hlam'.le
  have he0 : 0≤ε := (abs_nonneg _).trans h
  have hslo : 1/2≤s := by
    by_contra! hh
    nlinarith [mul_pos (show 0<s+1/2 by linarith) (sub_pos.mpr hh)]
  have E : (s⁻¹-1) * (s*(s+1)) = 1-lam := by
    field_simp
    nlinarith
  have hp : 0<s*(s+1) := by positivity
  have E' : |s⁻¹-1| *(s*(s+1))=|lam-1| := by rw [← abs_of_pos hp,← abs_mul,E,abs_sub_comm]
  have F : (1/2:ℝ)≤s*(s+1) := by nlinarith [sq_nonneg s]
  have G := mul_le_mul_of_nonneg_left F (abs_nonneg (s⁻¹-1))
  change |s⁻¹-1|≤2*ε
  linarith

def polarRight {J : ℕ} {G : Matrix (Fin J) (Fin J) ℂ} (hG : G.IsHermitian) :
    Matrix (Fin J) (Fin J) ℂ :=
    (hG.eigenvectorUnitary : Matrix (Fin J) (Fin J) ℂ) *
      Matrix.diagonal (fun i => (Real.sqrt (hG.eigenvalues i) : ℂ)⁻¹) *
      (hG.eigenvectorUnitary : Matrix (Fin J) (Fin J) ℂ).conjTranspose

theorem polarRight_entry_error {J : ℕ} {G : Matrix (Fin J) (Fin J) ℂ}
    (hG : G.IsHermitian) {ε : ℝ} (he : ε≤1/2)
    (h : ∀ k, |hG.eigenvalues k-1|≤ε) (i j : Fin J) :
    ‖(polarRight hG-1) i j‖≤(J:ℝ)*(2*ε) := by
  let Q : Matrix (Fin J) (Fin J) ℂ := hG.eigenvectorUnitary
  let d : Fin J → ℂ := fun i => (Real.sqrt (hG.eigenvalues i) : ℂ)⁻¹
  have E : Q*Q.conjTranspose = 1 :=
    unitary.coe_mul_star_self hG.eigenvectorUnitary
  have ED : Matrix.diagonal d - 1 = Matrix.diagonal (fun k => d k - 1) := by
    ext u v
    by_cases huv : u=v
    · subst v; simp
    · simp [huv]
  have H : polarRight hG-1 = Q*Matrix.diagonal (fun k => d k-1)*Q.conjTranspose := by
    rw [← ED, mul_sub, sub_mul, mul_one,E]
    rfl
  rw [H,Matrix.mul_apply]
  simp_rw [Matrix.mul_diagonal]
  calc
    _ ≤ ∑ k, ‖Q i k*(d k-1)*Q.conjTranspose k j‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin J, 2*ε := by
      apply Finset.sum_le_sum
      intro k _
      have hQi : ‖Q i k‖≤1 := entry_norm_bound_of_unitary hG.eigenvectorUnitary.property _ _
      have hQj : ‖Q.conjTranspose k j‖≤1 := by
        simpa [Matrix.conjTranspose_apply] using
          entry_norm_bound_of_unitary hG.eigenvectorUnitary.property j k
      have hd : ‖d k-1‖≤2*ε := by
        dsimp [d]
        rw [← Complex.ofReal_inv,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
        exact inv_sqrt_near_one he (h k)
      rw [norm_mul,norm_mul]
      have H₁ := mul_le_mul hQi hd (norm_nonneg _) (by norm_num : (0:ℝ)≤1)
      have H₂ := mul_le_mul H₁ hQj (norm_nonneg _) (show 0≤1*(2*ε) by
        have := (abs_nonneg _).trans (h k); positivity)
      simpa using H₂
    _ = _ := by simp [nsmul_eq_mul]

#print axioms polarRight_entry_error
end
end LLLCharge
