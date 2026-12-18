import LLLPolarQuantitative

open scoped BigOperators
namespace LLLCharge
noncomputable section

theorem polarRight_isometry {m n : ℕ} (U : Matrix (Fin m) (Fin n) ℂ)
    (hG : (U.conjTranspose*U).IsHermitian) (hp : ∀ k, 0<hG.eigenvalues k) :
    (U*polarRight hG).conjTranspose*(U*polarRight hG)=1 := by
  let Q : Matrix (Fin n) (Fin n) ℂ := hG.eigenvectorUnitary
  let D := Matrix.diagonal (fun k => (Real.sqrt (hG.eigenvalues k) : ℂ)⁻¹)
  obtain ⟨V,hV,E⟩ := exists_isometric_gram_repair U hG hp
  have H : U*polarRight hG=V*Q.conjTranspose := by
    rw [E]
    unfold polarRight
    simp [Matrix.mul_assoc,Q,D]
  rw [H, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hQ : Q*Q.conjTranspose=1 := unitary.coe_mul_star_self hG.eigenvectorUnitary
  calc
    _ = Q*(V.conjTranspose*V)*Q.conjTranspose := by simp [Matrix.mul_assoc]
    _ = _ := by rw [hV,Matrix.mul_one,hQ]

theorem actual_repair_column_entry_bound {m n : ℕ} (U : Matrix (Fin m) (Fin n) ℂ)
    (hG : (U.conjTranspose*U).IsHermitian) {ε R : ℝ} (he : ε≤1/2)
    (h : ∀ k, |hG.eigenvalues k-1|≤ε) (hU : ∀ i j, ‖U i j‖≤R)
    (hR : 0≤R) (i : Fin m) (j : Fin n) :
    ‖(U*polarRight hG-U) i j‖ ≤ (n:ℝ)^2*(2*ε)*R := by
  have E : U*polarRight hG-U = U*(polarRight hG-1) := by rw [Matrix.mul_sub,Matrix.mul_one]
  rw [E,Matrix.mul_apply]
  calc
    _ ≤ ∑ k, ‖U i k*(polarRight hG-1) k j‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin n, R*((n:ℝ)*(2*ε)) := Finset.sum_le_sum fun k _ => by
      rw [norm_mul]
      exact mul_le_mul (hU i k) (polarRight_entry_error hG he h k j) (norm_nonneg _) hR
    _ = _ := by simp [nsmul_eq_mul]; ring

theorem rank_one_telescope_entries {m n : ℕ} (U V : Matrix (Fin m) (Fin n) ℂ)
    (w : Fin n → ℂ) {δ R S : ℝ} (hδ : 0≤δ) (hR : 0≤R) (hS : 0≤S)
    (hU : ∀ i k, ‖U i k‖≤R) (hV : ∀ i k, ‖V i k‖≤S)
    (hUV : ∀ i k, ‖U i k-V i k‖≤δ) (i j : Fin m) :
    ‖(U*Matrix.diagonal w*U.conjTranspose - V*Matrix.diagonal w*V.conjTranspose) i j‖ ≤
      δ*(R+S)*(∑ k, ‖w k‖) := by
  let u := fun k => U i k*w k*star (U j k)
  let v := fun k => V i k*w k*star (V j k)
  have F (k : Fin n) :
      ‖u k-v k‖≤δ*(R+S)*‖w k‖ := by
    change ‖U i k*w k*star (U j k) - V i k*w k*star (V j k)‖ ≤ _
    rw [show U i k*w k*star (U j k)-V i k*w k*star (V j k) =
      (U i k-V i k)*w k*star (U j k) +
        V i k*w k*star (U j k-V j k) by rw [star_sub]; ring]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul,norm_star]
    have H₁ := mul_le_mul (mul_le_mul_of_nonneg_right (hUV i k) (norm_nonneg (w k)))
      (hU j k) (norm_nonneg (U j k)) (mul_nonneg hδ (norm_nonneg (w k)))
    have H₂ := mul_le_mul (mul_le_mul_of_nonneg_right (hV i k) (norm_nonneg (w k)))
      (hUV j k) (norm_nonneg (U j k-V j k)) (mul_nonneg hS (norm_nonneg (w k)))
    nlinarith
  rw [Matrix.sub_apply,Matrix.mul_apply,Matrix.mul_apply]
  simp_rw [Matrix.mul_diagonal,Matrix.conjTranspose_apply]
  change ‖(∑ k, u k) - ∑ k, v k‖≤_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun k _ => F k))

#print axioms polarRight_isometry
#print axioms rank_one_telescope_entries
end
end LLLCharge
