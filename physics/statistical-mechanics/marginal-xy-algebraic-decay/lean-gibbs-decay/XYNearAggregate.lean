import XYDyadic
open Finset
noncomputable section
namespace MarginalXY

def profileCost (F : ℕ → ℝ) (j : ℕ) : ℝ := 1 + ∑ l ∈ range (j+3), F l

lemma profileCost_mono (F : ℕ → ℝ) (hF : ∀ l, 0 ≤ F l) :
    Monotone (profileCost F) := by
  intro i j hij
  unfold profileCost
  exact add_le_add_left (sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
    (fun l _ _ => hF l)) _

lemma profileCost_nonnegative (F : ℕ → ℝ) (hF : ∀ l, 0 ≤ F l) (j : ℕ) :
    0 ≤ profileCost F j := add_nonneg zero_le_one (sum_nonneg fun l _ => hF l)

lemma sum_truncate (f : ℕ → ℝ) (N m : ℕ) (hm : m ≤ N)
    (hz : ∀ j, m ≤ j → f j = 0) : (∑ j ∈ range N, f j) = ∑ j ∈ range m, f j := by
  rw [← Finset.sum_filter_add_sum_filter_not (s := range N) (p := fun j => j < m) (f := f)]
  have hset : (range N).filter (fun j => j < m) = range m := by
    ext j
    simp only [mem_filter,mem_range]
    omega
  rw [hset]
  have hh : (∑ j ∈ (range N).filter (fun j => ¬j < m), f j) = 0 := by
    apply sum_eq_zero
    intro j hj
    exact hz _ (le_of_not_gt (mem_filter.mp hj).2)
  rw [hh,add_zero]

theorem comparable_weight_reindex (F g : ℕ → ℝ) (N m : ℕ) (hm : m ≤ N)
    (hF : ∀ l, 0 ≤ F l) (hg : ∀ j, m ≤ j → g j = 0) :
    (∑ j ∈ range N, (g j^2+g (j+1)^2)*profileCost F j) ≤
      2 * ∑ j ∈ range m, g j^2*profileCost F j := by
  let f := fun j => g j^2*profileCost F j
  have hz : ∀ j, m ≤ j → f j = 0 := fun j hj => by simp [f,hg j hj]
  have hf0 : ∀ j, 0 ≤ f j := fun j => mul_nonneg (sq_nonneg _) (profileCost_nonnegative F hF _)
  have hbase := sum_truncate f N m hm hz
  have hext := sum_truncate f (N+1) m (by omega) hz
  have hshift : ∑ j ∈ range N, f (j+1) ≤ ∑ j ∈ range m, f j := by
    rw [Finset.sum_range_succ'] at hext
    linarith [hf0 0]
  simp_rw [add_mul,Finset.sum_add_distrib]
  have hb : (∑ j ∈ range N, g (j+1)^2*profileCost F j) ≤ ∑ j ∈ range m, f j :=
    (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (profileCost_mono F hF (show j ≤ j+1 by omega)) (sq_nonneg _)).trans hshift
  change (∑ j ∈ range N, f j) + _ ≤ 2 * ∑ j ∈ range m, f j
  linarith

theorem comparable_aggregate_cost {ι : Type*} (P : Finset ι) (jTag lTag : ι → ℕ)
    (N D m : ℕ) (hm : m ≤ N) (C : ℝ) (hC : 0 ≤ C) (F g : ℕ → ℝ)
    (hF : ∀ l, 0 ≤ F l) (hg : ∀ j, m ≤ j → g j = 0) (w : ι → ℝ)
    (htags : ∀ p ∈ P, jTag p < N ∧ lTag p < D ∧ lTag p ≤ jTag p+2)
    (hcell : ∀ j ∈ range N, ∀ l ∈ range D,
      (∑ p ∈ P.filter (fun p => jTag p=j ∧ lTag p=l), w p) ≤ C*(g j^2+g (j+1)^2)*F l) :
    (∑ p ∈ P, w p) ≤ (2*C) * ∑ j ∈ range m, g j^2 * profileCost F j := by
  classical
  rw [shell_pair_sum P jTag lTag N D w (fun p hp => ⟨(htags p hp).1,(htags p hp).2.1⟩)]
  calc
    _ ≤ ∑ j ∈ range N, C*((g j^2+g (j+1)^2)*profileCost F j) := by
      apply sum_le_sum
      intro j hj
      let Q := (range D).filter (fun l => l ≤ j+2)
      have he :
          (∑ l ∈ range D, ∑ p ∈ P.filter (fun p => jTag p=j ∧ lTag p=l), w p) =
           ∑ l ∈ Q, ∑ p ∈ P.filter (fun p => jTag p=j ∧ lTag p=l), w p := by
        unfold Q
        rw [sum_filter]
        apply sum_congr rfl
        intro l _
        by_cases hl : l ≤ j+2
        · rw [if_pos hl]
        · have hz : P.filter (fun p => jTag p=j ∧ lTag p=l) = ∅ := by
            apply filter_eq_empty_iff.mpr
            intro p hp hp'
            exact hl (by simpa [hp'.1,hp'.2] using (htags p hp).2.2)
          rw [if_neg hl,hz,sum_empty]
      rw [he]
      calc
        _ ≤ ∑ l ∈ Q, C*(g j^2+g (j+1)^2)*F l :=
          sum_le_sum fun l hl => hcell j hj l (mem_filter.mp hl).1
        _ = C*(g j^2+g (j+1)^2)*(∑ l ∈ Q, F l) := by rw [mul_sum]
        _ ≤ _ := by
          rw [← mul_assoc]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hsub : Q ⊆ range (j+3) := fun l hl => mem_range.mpr (by have h := (mem_filter.mp hl).2; omega)
          apply (sum_le_sum_of_subset_of_nonneg hsub (fun l _ _ => hF l)).trans
          unfold profileCost
          linarith
    _ = C * ∑ j ∈ range N, (g j^2+g (j+1)^2)*profileCost F j := by rw [mul_sum]
    _ ≤ _ := by
      calc
        _ ≤ C*(2*∑ j ∈ range m, g j^2*profileCost F j) :=
          mul_le_mul_of_nonneg_left (comparable_weight_reindex F g N m hm hF hg) hC
        _ = _ := by ring

#print axioms comparable_aggregate_cost
end MarginalXY
