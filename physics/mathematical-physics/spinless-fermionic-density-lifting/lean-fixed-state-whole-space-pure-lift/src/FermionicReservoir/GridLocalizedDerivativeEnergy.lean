import FermionicReservoir.GridSlopes

/-!
# Exact sum of squared energies of the actual localized one-body derivatives

This is the pointwise weighted partition estimate (before Tonelli or
normalizing cell masses). The full countable lattice is present. A finite
sum is used only because both the true weights and true coordinate slopes
vanish outside the computed finite corners of the given spatial point.
-/

open scoped BigOperators
namespace FermionicReservoir

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem gridLocalizedDerivative_square_tsum_le
    (s : ℝ) (x : EuclideanSpace ℝ ι) (i : ι) (u a : ℝ) :
    (∑' k : ι → ℤ, (gridWeight s k x*a + gridPartial s k x i*u)^2) ≤
      2*a^2 + 2*u^2*((Real.pi/2)^2/s^2) := by
  let S := gridCorners s x
  have hz (k : ι → ℤ) (hk : k ∉ S) :
      (gridWeight s k x*a + gridPartial s k x i*u)^2 = 0 := by
    rw [gridWeight_eq_zero hk, gridPartial_eq_zero hk i]
    ring
  rw [tsum_eq_sum (s := S) hz]
  have hW : (∑ k ∈ S, (gridWeight s k x)^2) = 1 := gridWeight_square_partition_finite s x
  have hD : (∑ k ∈ S, (gridPartial s k x i)^2) ≤ (Real.pi/2)^2/s^2 := by
    have he : (∑' k : ι → ℤ, (gridPartial s k x i)^2) =
        ∑ k ∈ S, (gridPartial s k x i)^2 := by
      apply tsum_eq_sum
      intro k hk
      rw [gridPartial_eq_zero hk i]
      norm_num
    exact he ▸ gridPartial_square_sum s x i
  calc
    _ ≤ ∑ k ∈ S, ((2*a^2)*(gridWeight s k x)^2 +
          (2*u^2)*(gridPartial s k x i)^2) := by
      apply Finset.sum_le_sum
      intro k _
      nlinarith only [sq_nonneg (gridWeight s k x*a-gridPartial s k x i*u)]
    _ = (2*a^2)*∑ k ∈ S, (gridWeight s k x)^2 +
          (2*u^2)*∑ k ∈ S, (gridPartial s k x i)^2 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ _ := by
      rw [hW, mul_one]
      exact add_le_add_left (mul_le_mul_of_nonneg_left hD (by positivity)) _

end FermionicReservoir
