import CapRatio
open Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace SphericalCap

theorem product_deficit_le_sum (s : Finset ℕ) (r : ℕ → ℝ)
    (h₀ : ∀ j ∈ s, 0 ≤ r j) (h₁ : ∀ j ∈ s, r j ≤ 1) :
    1 - ∏ j ∈ s, r j ≤ ∑ j ∈ s, (1-r j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hs₀ := fun j hj => h₀ j (Finset.mem_insert_of_mem hj)
    have hs₁ := fun j hj => h₁ j (Finset.mem_insert_of_mem hj)
    have hp : ∏ i ∈ s, r i ≤ 1 := Finset.prod_le_one hs₀ hs₁
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hm := mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr (h₁ a (Finset.mem_insert_self a s)))
    linarith [ih hs₀ hs₁]

theorem geometric_deficit_majorant (a : ℝ) (j : ℕ) :
    Real.exp 6 * (2:ℝ) ^ (-((j:ℝ)-a)) =
      (Real.exp 6 * (2:ℝ)^a) * ((1/2:ℝ)^j) := by
  rw [neg_sub, Real.rpow_sub (by norm_num : (0:ℝ) < 2), Real.rpow_natCast, div_pow, one_pow]
  ring

#print axioms product_deficit_le_sum
#print axioms geometric_deficit_majorant
end SphericalCap
