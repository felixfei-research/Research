import SimplexConstruction
namespace TruncatedCircumradius
open Set
open scoped BigOperators
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem affineIndependent_of_positive_equidistant {ι : Type*} {z : ι → V} {D : ℝ} (hD : 0 < D)
    (h : ∀ i j, i ≠ j → dist (z i) (z j)=D) : AffineIndependent ℝ z := by
  classical
  rw [affineIndependent_iff]
  intro s w hs hz i hi
  let A := ∑ j ∈ s, w j * ‖z j‖^2
  have hh (i) (hi : i ∈ s) : -w i * D^2 = A := by
    have H1 : (∑ j ∈ s, w j * ‖z i-z j‖^2) = A := by
      have hrel (j : ι) : w j * ‖z i-z j‖^2 =
          w j*‖z i‖^2 - 2*(w j*(@inner ℝ V _ (z i) (z j))) + w j*‖z j‖^2 := by
        rw [norm_sub_sq_real]; ring
      have hinner : (∑ j ∈ s, w j * @inner ℝ V _ (z i) (z j)) = 0 := by
        calc
          _ = ∑ j ∈ s, @inner ℝ V _ (z i) (w j • z j) := by
            apply Finset.sum_congr rfl
            intro j _
            rw [real_inner_smul_right]
          _ = 0 := by rw [← inner_sum,hz,inner_zero_right]
      simp_rw [hrel,Finset.sum_add_distrib,Finset.sum_sub_distrib]
      rw [← Finset.sum_mul,hs,zero_mul,← Finset.mul_sum,hinner,mul_zero,sub_zero,zero_add]
    have H2 : (∑ j ∈ s, w j * ‖z i-z j‖^2) = -w i*D^2 := by
      have hrel (j : ι) : w j * ‖z i-z j‖^2 =
          w j*D^2 - (if i=j then w i*D^2 else 0) := by
        by_cases H : i=j
        · subst j
          simp
        · rw [← dist_eq_norm,h _ _ H,if_neg H,sub_zero]
      simp_rw [hrel,Finset.sum_sub_distrib,← Finset.sum_mul,hs,zero_mul]
      simp [hi]
      <;> ring
    exact H2.symm.trans H1
  have hsame (j) (hj : j ∈ s) : w j = w i := by
    have H := (hh j hj).trans (hh i hi).symm
    have H' : (w j-w i)*D^2=0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp H').resolve_right (pow_ne_zero _ hD.ne'))
  have H := Finset.sum_congr rfl hsame
  rw [hs,Finset.sum_const,nsmul_eq_mul] at H
  have hspos : 0 < (s.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨i,hi⟩
  exact (mul_eq_zero.mp H.symm).resolve_left hspos.ne'
end
end TruncatedCircumradius
