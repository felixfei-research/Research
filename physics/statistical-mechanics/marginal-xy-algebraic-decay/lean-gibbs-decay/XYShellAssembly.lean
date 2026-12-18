import XYCount
import XYShell
open Finset
noncomputable section
namespace MarginalXY

-- Reindex the actual finite bond sum by its shell pair tags, without
-- introducing or assuming a corresponding equality of bond counts.
theorem shell_pair_sum {ι : Type*} (S : Finset ι) (left right : ι → ℕ) (N D : ℕ)
    (f : ι → ℝ) (h : ∀ b ∈ S, left b < N ∧ right b < D) :
    (∑ b ∈ S, f b) =
      ∑ j ∈ range N, ∑ d ∈ range D, ∑ b ∈ S.filter (fun b => left b = j ∧ right b = d), f b := by
  classical
  have h₁ : ∀ b ∈ S, left b ∈ range N := fun b hb => mem_range.mpr (h b hb).1
  rw [← sum_fiberwise_of_maps_to h₁ f]
  apply sum_congr rfl
  intro j _
  have h₂ : ∀ b ∈ S.filter (fun b => left b = j), right b ∈ range D := fun b hb =>
    mem_range.mpr (h b (mem_filter.mp hb).1).2
  rw [← sum_fiberwise_of_maps_to h₂ f]
  apply sum_congr rfl
  intro d _
  rw [filter_filter]

theorem actual_far_sum_reduction {ι : Type*} (S : Finset ι) (left gap : ι → ℕ)
    (N D m : ℕ) (ε C : ℝ) (hε : ε ≤ Real.log (3/2)) (hC : 0 ≤ C)
    (g : ℕ → ℝ) (f : ι → ℝ) (h : ∀ b ∈ S, left b < N ∧ gap b < D)
    (hgap : ∀ b ∈ S, 2 ≤ gap b)
    (hcell : ∀ j ∈ range N, ∀ d ∈ range D,
      (∑ b ∈ S.filter (fun b => left b = j ∧ gap b = d), f b) ≤
      C * (1/4:ℝ)^d * Real.exp (ε*((d:ℝ)+1)) * ((d:ℝ)+1) *
        ∑ r ∈ range (d+1), XYShell.profile m g (j+r)) :
    (∑ b ∈ S, f b) ≤ C * (384/7:ℝ) * ∑ i ∈ range m, (g i)^2 := by
  classical
  rw [shell_pair_sum S left gap N D f h]
  have hz (j d : ℕ) (hd : ¬2 ≤ d) :
      S.filter (fun b => left b = j ∧ gap b = d) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro b hb htag
    exact hd (htag.2 ▸ hgap b hb)
  have he (j : ℕ) :
      (∑ d ∈ range D, ∑ b ∈ S.filter (fun b => left b = j ∧ gap b = d), f b) =
      ∑ d ∈ (range D).filter (fun d => 2 ≤ d), ∑ b ∈ S.filter (fun b => left b = j ∧ gap b = d), f b := by
    rw [sum_filter]
    apply sum_congr rfl
    intro d _
    by_cases hd : 2 ≤ d
    · rw [if_pos hd]
    · rw [if_neg hd, hz j d hd, sum_empty]
  simp_rw [he]
  rw [sum_comm]
  calc
    _ ≤ ∑ d ∈ (range D).filter (fun d => 2 ≤ d), ∑ j ∈ range N,
        C * (1/4:ℝ)^d * Real.exp (ε*((d:ℝ)+1)) * ((d:ℝ)+1) *
          ∑ r ∈ range (d+1), XYShell.profile m g (j+r) :=
      sum_le_sum fun d hd => sum_le_sum fun j hj => hcell j hj d (mem_filter.mp hd).1
    _ = C * (∑ d ∈ (range D).filter (fun d => 2 ≤ d), XYShell.weighted ε N m d g) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro d _
      unfold XYShell.weighted XYShell.band
      rw [← mul_sum]
      ring
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (XYShell.separated_bound ε hε N m D g) hC

#print axioms actual_far_sum_reduction
end MarginalXY
