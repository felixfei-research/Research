import CompactContact
namespace TruncatedCircumradius
open Set
open scoped BigOperators RealInnerProductSpace
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem weighted_pair_square {ι : Type*} [Fintype ι] (w : ι → ℝ) (v : ι → V)
    (hw : ∑ i, w i = 1) (hv : ∑ i, w i • v i = 0) :
    (∑ i, ∑ j, w i*w j*‖v i-v j‖^2) = 2*∑ i, w i*‖v i‖^2 := by
  have hnorm (i j : ι) : w i*w j*‖v i-v j‖^2 =
      w j*(w i*‖v i‖^2) + w i*(w j*‖v j‖^2) -
        (2*w i)*(w j*(@inner ℝ V _ (v i) (v j))) := by
    rw [norm_sub_sq_real]
    ring
  have hinner (i : ι) : ∑ j, w j * @inner ℝ V _ (v i) (v j) = 0 := by
    calc
      (∑ j, w j * @inner ℝ V _ (v i) (v j)) =
          ∑ j, @inner ℝ V _ (v i) (w j • v j) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [real_inner_smul_right]
      _ = 0 := by rw [← inner_sum,hv,inner_zero_right]
  have hrow (i : ι) : (∑ j, w i*w j*‖v i-v j‖^2) =
      w i*‖v i‖^2 + w i*(∑ j, w j*‖v j‖^2) := by
    simp_rw [hnorm,Finset.sum_sub_distrib,Finset.sum_add_distrib]
    rw [← Finset.sum_mul,← Finset.mul_sum,← Finset.mul_sum,hw,hinner,one_mul,mul_zero,sub_zero]
  simp_rw [hrow,Finset.sum_add_distrib,← Finset.sum_mul,hw,one_mul]
  ring

theorem weighted_sq_ge_inv_card {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ℝ) (h : ∑ i, w i = 1) : ((Fintype.card ι : ℕ):ℝ)⁻¹ ≤ ∑ i, w i^2 := by
  let m : ℝ := Fintype.card ι
  have hm : 0 < m := by dsimp [m]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)
  have H : ∑ i, (w i-m⁻¹)^2 = (∑ i, w i^2)-m⁻¹ := by
    simp_rw [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,
      ← Finset.mul_sum,h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,m]
    field_simp [show (Fintype.card ι:ℝ) ≠ 0 from hm.ne']
    <;> ring
  exact sub_nonneg.mp (H ▸ Finset.sum_nonneg (fun _ _ => sq_nonneg _))
end
end TruncatedCircumradius
