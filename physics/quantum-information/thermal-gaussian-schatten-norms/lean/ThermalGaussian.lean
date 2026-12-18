import Mathlib.Tactic
open Set
open scoped BigOperators
namespace ThermalGaussian
noncomputable def extension (m : ℕ) (b : ℝ) :=
  (1+b)*(∑ j ∈ Finset.range m, ((m.choose (j+1):ℝ)-1)*b^j)
theorem coefficient_identity (m : ℕ) (b : ℝ) (hb : 0 < b) :
    (1+b)/b*((1+b)^m - ∑ j ∈ Finset.range (m+1), b^j) = extension m b := by
  have hdiff : (1+b)^m - (∑ j ∈ Finset.range (m+1), b^j) =
      b*(∑ j ∈ Finset.range m, ((m.choose (j+1):ℝ)-1)*b^j) := by
    rw [add_comm (1:ℝ), add_pow, ← Finset.sum_sub_distrib, Finset.sum_range_succ']
    simp only [one_pow,mul_one,pow_zero,Nat.choose_zero_right,Nat.cast_one,one_mul,sub_self,add_zero,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_succ]
    ring
  rw [hdiff,extension]
  field_simp [hb.ne']
theorem coefficient_nonnegative (m j : ℕ) (hj : j ∈ Finset.range m) :
    0 ≤ (m.choose (j+1):ℝ)-1 := by
  exact sub_nonneg.mpr (by exact_mod_cast (Nat.choose_pos (Finset.mem_range.mp hj) : 0 < m.choose (j+1)))
theorem coefficient_monotone (m : ℕ) : MonotoneOn (extension m) (Ici 0) := by
  intro x hx y hy hxy
  unfold extension
  apply mul_le_mul
  · linarith
  · apply Finset.sum_le_sum
    intro j hj
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy _) (coefficient_nonnegative m j hj)
  · exact Finset.sum_nonneg (fun j hj => mul_nonneg (coefficient_nonnegative m j hj) (pow_nonneg hx _))
  · have : 0 ≤ y := hy
    positivity
theorem endpoint_reduction (m : ℕ) (b : ℝ) (hb : (1:ℝ)/2 ≤ b) :
    (1+1/2)/(1/2)*((1+1/2)^m - ∑ j ∈ Finset.range (m+1), (1/2:ℝ)^j)
      ≤ (1+b)/b*((1+b)^m - ∑ j ∈ Finset.range (m+1), b^j) := by
  rw [coefficient_identity m _ (by norm_num),coefficient_identity m _ (by linarith)]
  exact coefficient_monotone m (by norm_num : (1:ℝ)/2 ∈ Ici 0)
    (show b ∈ Ici 0 from le_trans (by norm_num) hb) hb
end ThermalGaussian
#print axioms ThermalGaussian.coefficient_identity
#print axioms ThermalGaussian.coefficient_monotone
#print axioms ThermalGaussian.endpoint_reduction
