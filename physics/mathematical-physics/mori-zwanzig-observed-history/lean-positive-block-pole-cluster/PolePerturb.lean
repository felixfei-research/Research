import PoleClusterBound
noncomputable section
namespace MZPoleCluster
open Matrix
open scoped Matrix.Norms.L2Operator
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
local notation "Mat" => Matrix I I ℂ

theorem inverse_difference_bound {A D : Mat} (ha : A.det ≠ 0)
    (hs : ‖A⁻¹*(D-A)‖ ≤ 1/2) :
    D.det ≠ 0 ∧ ‖D⁻¹-A⁻¹‖ ≤ 2 * ‖A⁻¹‖^2 * ‖D-A‖ := by
  have hd := invertible_of_neumann_relative ha (hs.trans_lt (by norm_num))
  have HA := isUnit_iff_ne_zero.mpr ha
  have HD := isUnit_iff_ne_zero.mpr hd
  have e : (A⁻¹*(D-A))*D⁻¹ = A⁻¹-D⁻¹ := by
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ HD,
      Matrix.mul_one,Matrix.nonsing_inv_mul _ HA,Matrix.one_mul]
  have e' : D⁻¹-A⁻¹ = -((A⁻¹*(D-A))*D⁻¹) := by rw [e,neg_sub]
  have d : ‖D⁻¹-A⁻¹‖ ≤ ‖A⁻¹*(D-A)‖ * ‖D⁻¹‖ := by
    rw [e',norm_neg]
    exact norm_mul_le _ _
  have b : ‖D⁻¹‖ ≤ 2*‖A⁻¹‖ := by
    have j := norm_le_norm_add_norm_sub (A⁻¹) (D⁻¹)
    rw [norm_sub_rev] at j
    have k := mul_le_mul_of_nonneg_right hs (norm_nonneg (D⁻¹))
    linarith
  refine ⟨hd,d.trans ?_⟩
  calc
    _ ≤ (‖A⁻¹‖*‖D-A‖)*(2*‖A⁻¹‖) :=
      mul_le_mul (norm_mul_le _ _) b (norm_nonneg _) (by positivity)
    _ = _ := by ring

#print axioms inverse_difference_bound
end MZPoleCluster
