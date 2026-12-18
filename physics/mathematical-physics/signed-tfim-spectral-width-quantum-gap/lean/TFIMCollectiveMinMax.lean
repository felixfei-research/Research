import TFIMCollectiveCasimir

namespace SignedTFIM
open scoped Matrix BigOperators

/-- The complement of one specified real eigenvector has the spectral lower bound of the remaining indices. -/
theorem realMatrix_quadratic_lower_excluding_eigenvector
    {S : Type*} [Fintype S] [DecidableEq S] (H : Matrix S S ℝ) (hH : H.IsHermitian)
    (i : S) (c : ℝ) (hc : ∀ j ≠ i, c ≤ hH.eigenvalues j) (v : S → ℝ)
    (hv : ∑ s, (hH.eigenvectorBasis i) s * v s = 0) :
    c * (∑ s, (v s)^2) ≤ quadratic H v := by
  let U : Matrix S S ℝ := hH.eigenvectorUnitary
  let x := Uᵀ *ᵥ v
  have hU : U*Uᵀ=1 := by
    have hh : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.property
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at hh
  have hEig : H = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
    simpa [U,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using hH.spectral_theorem
  have hxi : x i = 0 := by
    change (∑ s, U s i * v s)=0
    simpa only [U,Matrix.IsHermitian.eigenvectorUnitary_apply] using hv
  have hnorm : v ⬝ᵥ v = x ⬝ᵥ x := by
    change _ = (Uᵀ *ᵥ v) ⬝ᵥ (Uᵀ *ᵥ v)
    rw [Matrix.dotProduct_mulVec, show (Uᵀ *ᵥ v) ᵥ* Uᵀ = U *ᵥ (Uᵀ *ᵥ v) from
      Matrix.vecMul_transpose U _,Matrix.mulVec_mulVec,hU,Matrix.one_mulVec]
  have hdiag : quadratic H v = x ⬝ᵥ (Matrix.diagonal hH.eigenvalues *ᵥ x) := by
    calc
      _ = v ⬝ᵥ ((U * Matrix.diagonal hH.eigenvalues * Uᵀ) *ᵥ v) :=
        (quadratic_eq_dotProduct H v).trans (congrArg (fun A => v ⬝ᵥ (A *ᵥ v)) hEig)
      _ = _ := by
        have hx : v ᵥ* U = x := by
          unfold x
          simpa only [Matrix.transpose_transpose] using Matrix.vecMul_transpose Uᵀ v
        rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,hx]
  have hs : (∑ s, (v s)^2) = ∑ s, (x s)^2 := by simpa [dotProduct,pow_two] using hnorm
  rw [hs,hdiag,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [Matrix.mulVec_diagonal]
  by_cases hj : j=i
  · subst j
    simp [hxi]
  · calc
      _ ≤ hH.eigenvalues j*(x j)^2 := mul_le_mul_of_nonneg_right (hc j hj) (sq_nonneg (x j))
      _ = _ := by ring
#print axioms realMatrix_quadratic_lower_excluding_eigenvector

theorem quadratic_linear_combination_real {S : Type*} [Fintype S]
    (H : Matrix S S ℝ) (u v : S → ℝ) (a b : ℝ) :
    quadratic H (fun s => a*u s+b*v s) =
      a^2*quadratic H u+b^2*quadratic H v+
      a*b*(u ⬝ᵥ (H *ᵥ v)+v ⬝ᵥ (H *ᵥ u)) := by
  simp only [quadratic,dotProduct,Matrix.mulVec]
  simp_rw [Finset.mul_sum,← Finset.sum_add_distrib]
  simp_rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_congr rfl (fun j _ => by ring)

theorem normSq_linear_combination_real {S : Type*} [Fintype S] (u v : S → ℝ) (a b : ℝ) :
    (∑ s, (a*u s+b*v s)^2) =
      a^2*(∑ s, (u s)^2)+b^2*(∑ s, (v s)^2)+2*a*b*(∑ s, u s*v s) := by
  simp_rw [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun s _ => by ring)

/-- Two orthonormal probes with vanishing mixed energy control the least remaining eigenvalue. -/
theorem realMatrix_exists_other_eigenvalue_le_of_two_probes
    {S : Type*} [Fintype S] [DecidableEq S] [Nontrivial S]
    (H : Matrix S S ℝ) (hH : H.IsHermitian) (i : S)
    (u v : S → ℝ) (hu : ∑ s, (u s)^2=1) (hv : ∑ s, (v s)^2=1)
    (huv : ∑ s, u s*v s=0)
    (hQ : u ⬝ᵥ (H *ᵥ v)+v ⬝ᵥ (H *ᵥ u)=0)
    (c : ℝ) (hU : quadratic H u ≤ c) (hV : quadratic H v ≤ c) :
      ∃ j ≠ i, hH.eigenvalues j ≤ c := by
  classical
  let F := fun w : S → ℝ => ∑ s, (hH.eigenvectorBasis i) s * w s
  obtain ⟨a,b,hab,hcoeff⟩ : ∃ a b : ℝ, 0 < a^2+b^2 ∧ a*F u+b*F v=0 := by
    by_cases h : F u = 0
    · exact ⟨1,0,by norm_num,by simp [h]⟩
    · refine ⟨F v,-F u,?_ ,by ring⟩
      nlinarith [sq_nonneg (F v),sq_pos_of_ne_zero h]
  let w := fun s => a*u s+b*v s
  have hw : ∑ s, (hH.eigenvectorBasis i) s * w s = 0 := by
    change F w = 0
    unfold F w
    simp_rw [mul_add, mul_left_comm ((hH.eigenvectorBasis i) _) a, mul_left_comm ((hH.eigenvectorBasis i) _) b]
    rwa [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  have hnorm : ∑ s, (w s)^2 = a^2+b^2 := by
    unfold w
    rw [normSq_linear_combination_real,hu,hv,huv]
    ring
  have hUp : quadratic H w ≤ c*(a^2+b^2) := by
    unfold w
    rw [quadratic_linear_combination_real,hQ,mul_zero,add_zero]
    nlinarith [mul_le_mul_of_nonneg_left hU (sq_nonneg a),mul_le_mul_of_nonneg_left hV (sq_nonneg b)]
  obtain ⟨j,hj,hmin⟩ : ∃ j ≠ i, ∀ k ≠ i, hH.eigenvalues j ≤ hH.eigenvalues k := by
    let t := Finset.univ.erase i
    have ht : t.Nonempty := by
      obtain ⟨j,hj⟩ := exists_ne i
      exact ⟨j,Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩⟩
    obtain ⟨j,hjt,hm⟩ := Finset.exists_min_image t hH.eigenvalues ht
    refine ⟨j,(Finset.mem_erase.mp hjt).1,fun k hk => hm k (Finset.mem_erase.mpr ⟨hk,Finset.mem_univ _⟩)⟩
  have hLo := realMatrix_quadratic_lower_excluding_eigenvector H hH i _ hmin w hw
  rw [hnorm] at hLo
  exact ⟨j,hj,(mul_le_mul_right hab).mp (hLo.trans hUp)⟩

#print axioms realMatrix_exists_other_eigenvalue_le_of_two_probes
end SignedTFIM
