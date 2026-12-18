import FringeFinSplit
import FringeConditioning

open scoped BigOperators ENNReal
namespace GWFringe

def incrementSum {n : ℕ} (x : Fin n → ℕ) : ℤ :=
  ∑ i, ((x i : ℤ) - 1)

theorem prefixQueue_total {n : ℕ} (x : Fin (n+1) → ℕ) :
    prefixQueue (finWord x) (n+1) = incrementSum x := by
  unfold prefixQueue incrementSum
  rw [← Fin.sum_univ_eq_sum_range (fun i => (finWord x i : ℤ)-1)]
  congr 1
  funext i
  congr 2
  apply congrArg x
  apply Fin.ext
  exact Nat.mod_eq_of_lt i.isLt

theorem incrementSum_split {m k : ℕ} (x : Fin (m+k) → ℕ) :
    incrementSum x = incrementSum (leftWord x) + incrementSum (rightWord x) := by
  unfold incrementSum
  rw [Fin.sum_univ_add]
  rfl

theorem prefix_head {m k : ℕ} (x : Fin ((m+1)+k) → ℕ) (r : ℕ) (hr : r ≤ m+1) :
    prefixQueue (finWord (leftWord x)) r =
      prefixQueue (finWord (x ∘ Fin.cast (by omega : m+k+1=(m+1)+k))) r := by
  unfold prefixQueue
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have H : finWord (leftWord x) i =
      finWord (x ∘ Fin.cast (by omega : m+k+1=(m+1)+k)) i := by
    apply congrArg x
    apply Fin.ext
    change i % (m+1) = i % (m+k+1)
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [H]

#print axioms prefix_head
end GWFringe

namespace GWFringe
open scoped ENNReal

def asJoin {m k : ℕ} (x : Fin (m+k+1) → ℕ) : Fin ((m+1)+k) → ℕ :=
  x ∘ Fin.cast (by omega)

def unJoin {m k : ℕ} (x : Fin ((m+1)+k) → ℕ) : Fin (m+k+1) → ℕ :=
  x ∘ Fin.cast (by omega)

def joinEquiv (m k : ℕ) : (Fin ((m+1)+k) → ℕ) ≃ (Fin (m+k+1) → ℕ) :=
  { toFun := unJoin
    invFun := asJoin
    left_inv := by intro x; funext i; rfl
    right_inv := by intro x; funext i; rfl }

theorem left_firstBlock_iff {m k : ℕ} (x : Fin (m+k+1) → ℕ) :
    (Total (leftWord (asJoin x)) ∧ GoodWord (leftWord (asJoin x))) ↔
      FirstBlock (finWord x) 0 (m+1) := by
  have H (r : ℕ) (hr : r ≤ m+1) :
      prefixQueue (finWord (leftWord (asJoin x))) r = prefixQueue (finWord x) r := by
    simpa only [show ((asJoin x) ∘ Fin.cast (by omega : m+k+1=(m+1)+k)) = x from by
      funext i; rfl] using prefix_head (asJoin x) r hr
  unfold Total GoodWord FirstBlock
  simp only [zero_add, prefixQueue_zero, zero_sub, Nat.zero_lt_succ, true_and]
  rw [H _ (by omega)]
  exact and_congr_right fun _ => forall₂_congr fun r hr => by rw [H _ hr.le]

theorem total_asJoin_iff {m k : ℕ} (x : Fin (m+k+1) → ℕ) :
    Total x ↔ incrementSum (asJoin (m := m) (k := k) x) = -1 := by
  unfold Total
  rw [prefixQueue_total]
  have E : incrementSum (asJoin (m := m) (k := k) x) = incrementSum x := by
    unfold incrementSum
    exact Equiv.sum_comp (finCongr (by omega)) (fun i => ((x i : ℤ)-1))
  rw [E]

noncomputable def headReward {m k : ℕ} (f : (Fin (m+1) → ℕ) → ℝ≥0∞)
    (x : Fin (m+k+1) → ℕ) : ℝ≥0∞ :=
  restrictWord (fun y => Total y ∧ GoodWord y) f (leftWord (asJoin x))

theorem block_total_factor {m k : ℕ} (p : ℕ → ℝ≥0∞) (f : (Fin (m+1) → ℕ) → ℝ≥0∞) :
    weighted p (restrictWord Total (headReward (k := k) f)) =
    weighted p (restrictWord (fun y => Total y ∧ GoodWord y) f) *
      weighted p (restrictWord (fun y : Fin k → ℕ => incrementSum y = 0) (fun _ => 1)) := by
  classical
  rw [← weighted_fin_split]
  unfold weighted
  rw [← (joinEquiv m k).tsum_eq]
  congr 1
  funext x
  have hx : asJoin ((joinEquiv m k) x) = x := (joinEquiv m k).left_inv x
  have hw : wordWeight p ((joinEquiv m k) x) = wordWeight p x :=
    Equiv.prod_comp (finCongr (by omega)) (fun i => p (x i))
  rw [hw]
  unfold headReward
  by_cases H : Total (leftWord x) ∧ GoodWord (leftWord x)
  · have he : incrementSum (leftWord x) = -1 := by
      simpa only [Total, prefixQueue_total] using H.1
    have hT : Total ((joinEquiv m k) x) ↔ incrementSum (rightWord x) = 0 := by
      rw [total_asJoin_iff, hx, incrementSum_split, he]
      omega
    by_cases hzero : incrementSum (rightWord x) = 0 <;>
      simp [restrictWord, hx, H, hT, hzero]
  · simp [restrictWord, hx, H]

#print axioms left_firstBlock_iff
#print axioms block_total_factor
end GWFringe

namespace GWFringe
open scoped ENNReal

/-- Exact size-resolved conditioned fringe identity for depth-first
Łukasiewicz queue codes, at total size m+k+1 and fringe size m+1. -/
theorem conditioned_size_fringe_identity {m k : ℕ} (p : ℕ → ℝ≥0∞)
    (f : (Fin (m+1) → ℕ) → ℝ≥0∞) :
    conditionedFringeExpectation p (headReward (k := k) f) =
      (m+k+1 : ℝ≥0∞) *
        (weighted p (restrictWord (fun y => Total y ∧ GoodWord y) f) *
          weighted p (restrictWord (fun y : Fin k → ℕ => incrementSum y = 0)
            (fun _ => 1))) / totalMass (n := m+k) p := by
  rw [conditionedFringeExpectation_eq, block_total_factor]
  simp only [Nat.cast_add]

#print axioms conditioned_size_fringe_identity
end GWFringe
