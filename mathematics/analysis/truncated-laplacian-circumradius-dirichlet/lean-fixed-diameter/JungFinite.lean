import ContactVariance
namespace TruncatedCircumradius
open Set
open scoped BigOperators
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem finite_jung_ball {ι : Type*} [Fintype ι] [Nonempty ι] (w : ι → ℝ) (v : ι → V)
    {D R : ℝ} (hD : 0 < D) (hw : ∀ i, 0 < w i)
    (hs : ∑ i, w i = 1) (hz : ∑ i, w i • v i = 0) (hR : ∀ i, ‖v i‖ = R)
    (hd : ∀ i j, ‖v i-v j‖ ≤ D) :
    2*R^2 ≤ D^2*(1-(Fintype.card ι:ℝ)⁻¹) ∧
      (2*R^2 = D^2*(1-(Fintype.card ι:ℝ)⁻¹) → ∀ i j, i ≠ j → ‖v i-v j‖ = D) := by
  classical
  let a : ι → ι → ℝ := fun i j => w i*w j*((if i=j then 0 else D^2)-‖v i-v j‖^2)
  have ha (i j) : 0 ≤ a i j := by
    apply mul_nonneg (mul_nonneg (hw i).le (hw j).le)
    by_cases H : i=j
    · subst j; simp
    · simp [H]
      nlinarith [hd i j,norm_nonneg (v i-v j)]
  have hsum : (∑ i, ∑ j, a i j) = D^2*(1-∑ i, w i^2)-2*R^2 := by
    have h1 := weighted_pair_square w v hs hz
    simp_rw [hR,← Finset.sum_mul,hs,one_mul] at h1
    have hdia (i : ι) : ∑ j, w i*w j*(if i=j then 0 else D^2) =
        w i * D^2 - w i^2*D^2 := by
      have H (j : ι) : w i*w j*(if i=j then 0 else D^2) =
          w i*w j*D^2 - (if i=j then w i^2*D^2 else 0) := by
        split_ifs with h
        · subst j; ring
        · ring
      simp_rw [H,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,hs,mul_one]
      simp [eq_comm]
    simp_rw [a,mul_sub,Finset.sum_sub_distrib,hdia]
    rw [h1,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.sum_mul,hs,one_mul]
    ring
  have H0 : 0 ≤ ∑ i, ∑ j, a i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ha i j
  have H1 : 2*R^2 ≤ D^2*(1-∑ i, w i^2) := by rwa [hsum,sub_nonneg] at H0
  have H2 := mul_le_mul_of_nonneg_left
    (sub_le_sub_left (weighted_sq_ge_inv_card w hs) 1) (sq_nonneg D)
  refine ⟨H1.trans H2,?_⟩
  intro hEq i j hij
  have hzero : ∑ i, ∑ j, a i j = 0 := by rw [hsum,hEq]; linarith
  have hi : ∑ j, a i j = 0 := by
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => ha i j)).1
      hzero i (Finset.mem_univ _)
  have hj : a i j = 0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => ha i j)).1 hi j (Finset.mem_univ _)
  have hh : D^2-‖v i-v j‖^2=0 := by
    exact (mul_eq_zero.mp (by simpa [a,hij] using hj)).resolve_left
      (mul_ne_zero (hw i).ne' (hw j).ne')
  nlinarith [norm_nonneg (v i-v j)]
end
end TruncatedCircumradius
