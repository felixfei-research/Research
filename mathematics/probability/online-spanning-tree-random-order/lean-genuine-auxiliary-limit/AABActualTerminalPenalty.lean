import AABActualExpectedCost

open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl
open scoped ENNReal NNReal BigOperators Interval Topology
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1000000
variable {n K : ℕ}

def virtualComponentCount (b : VirtualPartition n) : ℕ :=
  (Finset.univ.filter (fun j : Option (Fin n) => 0 < (blockMembers b j).card)).card

theorem virtualComponentCount_exact (b : VirtualPartition n) (hb : validVirtual b K) :
    virtualComponentCount b =
      (∑ k : Fin K,(smallBlocks b k).card) +
        (if 0 < (blockMembers b none).card then 1 else 0) := by
  classical
  let m (j : Option (Fin n)) := (blockMembers b j).card
  have hs (j : Option (Fin n)) : (∑ k : Fin K, if m j = k.val+1 then (1:ℕ) else 0) =
      if 0 < m j ∧ m j ≤ K then 1 else 0 := by
    split
    · rename_i hh
      let k : Fin K := ⟨m j-1,by omega⟩
      have hk : m j = k.val+1 := by dsimp [k]; omega
      rw [Finset.sum_eq_single k]
      · simp [hk]
      · intro i _ hi
        have hn : m j ≠ i.val+1 := fun he => hi (Fin.ext (by omega))
        simp [hn]
      · simp
    · rename_i hh
      apply Finset.sum_eq_zero
      intro k _
      have hnk : m j ≠ k.val+1 := by have := k.isLt; omega
      simp [hnk]
  have ht : (∑ k : Fin K,(smallBlocks b k).card) =
      ∑ j : Option (Fin n), if 0 < m j ∧ m j ≤ K then 1 else 0 := by
    calc
      _ = ∑ k : Fin K, ∑ j : Option (Fin n), if m j = k.val+1 then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro k _
        rw [← Finset.sum_filter]
        simp [smallBlocks,m]
      _ = _ := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun j _ => hs j)
  have hj (j : Option (Fin n)) :
      (if 0 < m j then (1:ℕ) else 0) =
        (if 0 < m j ∧ m j ≤ K then 1 else 0) +
         (if j = none ∧ 0 < m j then 1 else 0) := by
    cases j with
    | none =>
      rcases hb.1 with h0 | hg
      · simp [m,h0]
      · have hk : ¬ m none ≤ K := not_le.mpr hg
        have hp : 0 < m none := (Nat.zero_le K).trans_lt hg
        simp [hp,hk]
    | some j =>
      have h := hb.2 j
      by_cases hp : 0 < m (some j)
      · simp [hp,show m (some j) ≤ K from h]
      · simp [hp]
  have hv : virtualComponentCount b = ∑ j : Option (Fin n), if 0 < m j then 1 else 0 := by
    rw [← Finset.sum_filter]
    simp [virtualComponentCount,m]
  rw [hv,ht]
  simp_rw [hj,Finset.sum_add_distrib]
  congr 1
  have he : (∑ j : Option (Fin n), if j = none ∧ 0 < m j then (1:ℕ) else 0) =
      if 0 < m none then 1 else 0 := by
    rw [Finset.sum_eq_single none]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  exact he

theorem terminal_gap_at_most_one (K : ℕ) {b : VirtualPartition n} (hb : validVirtual b K)
    {A : ℝ} (hA : 0 ≤ A) (hn : 0 < n) :
    |terminal A (virtualState b K) - A * ((virtualComponentCount b:ℝ)-1)/n| ≤ A/n := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold terminal virtualState
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul,← Nat.cast_sum,virtualComponentCount_exact b hb,Nat.cast_add]
  by_cases h : 0 < (blockMembers b none).card
  · simp [h,← mul_assoc]
    exact mul_nonneg hA (inv_nonneg.mpr (Nat.cast_nonneg n))
  · simp only [h,if_false,Nat.cast_zero,add_zero]
    have he (x : ℝ) : A * (x * (n:ℝ)⁻¹) -
        A * (x-1) * (n:ℝ)⁻¹ = A*(n:ℝ)⁻¹ := by ring
    rw [he,abs_of_nonneg (mul_nonneg hA (inv_nonneg.mpr (Nat.cast_nonneg n)))]

#print axioms terminal_gap_at_most_one
