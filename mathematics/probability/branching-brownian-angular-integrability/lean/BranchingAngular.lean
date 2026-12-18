import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
open Filter
open scoped Topology BigOperators
namespace BranchingAngular
theorem family_split {ι : Type*} {κ : ι → Type*} (S : Finset ι)
    (C : ∀ i, Finset (κ i)) (u : ι → ℝ) (y : ∀ i, κ i → ℝ) :
    (∑ i ∈ S, ∑ j ∈ C i, Real.exp (u i+y i j)) =
      (∑ i ∈ S, Real.exp (u i)*(∑ j ∈ C i, Real.exp (y i j))) ∧
    (∑ i ∈ S, ∑ j ∈ C i, -(u i+y i j)*Real.exp (u i+y i j)) =
      (∑ i ∈ S, Real.exp (u i)*((∑ j ∈ C i, -y i j*Real.exp (y i j)) -
        u i*(∑ j ∈ C i, Real.exp (y i j)))) := by
  constructor
  · apply Finset.sum_congr rfl
    intro i _
    simp_rw [Real.exp_add, Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro i _
    simp_rw [mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [Real.exp_add]
    ring
theorem selected_domination {ι α : Type*} {κ : ι → Type*} {L : Filter α} [L.NeBot]
    (S : Finset ι) (C : α → ∀ i, Finset (κ i)) (u : ι → ℝ)
    (y : α → ∀ i, κ i → ℝ) (Z : ι → ℝ)
    (hW : ∀ i ∈ S, Tendsto (fun t => ∑ j ∈ C t i, Real.exp (y t i j)) L (𝓝 0))
    (hZ : ∀ i ∈ S, Tendsto (fun t => ∑ j ∈ C t i, -y t i j*Real.exp (y t i j)) L (𝓝 (Z i)))
    (h0 : ∀ i ∈ S, 0 ≤ Z i) :
    Tendsto (fun t => ∑ i ∈ S, ∑ j ∈ C t i, -(u i+y t i j)*Real.exp (u i+y t i j))
      L (𝓝 (∑ i ∈ S, Real.exp (u i)*Z i)) ∧
    ∀ v ∈ S, Real.exp (u v)*Z v ≤ ∑ i ∈ S, Real.exp (u i)*Z i := by
  constructor
  · simp_rw [(family_split S (C _) u (y _)).2]
    apply tendsto_finset_sum
    intro i hi
    simpa using ((hZ i hi).sub ((hW i hi).const_mul (u i))).const_mul (Real.exp (u i))
  · intro v hv
    exact Finset.single_le_sum (fun i hi => mul_nonneg (Real.exp_pos _).le (h0 i hi)) hv
end BranchingAngular
#print axioms BranchingAngular.family_split
#print axioms BranchingAngular.selected_domination
