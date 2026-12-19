import AABRepairConcat
open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators Interval Topology
noncomputable section
namespace AABFluid
open Classical
variable {n : ℕ}

theorem repair_filter_time_partition {E : Type*} (T : E → ℝ) (L : List E) (a : ℝ)
    (hs : L.Pairwise fun e e' => T e ≤ T e') :
    L.filter (fun e => decide (T e ≤ a)) ++ L.filter (fun e => decide (a < T e)) = L := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    obtain ⟨ht,hT⟩ := List.pairwise_cons.mp hs
    by_cases h : T e ≤ a
    · simp [List.filter_cons,h,not_lt_of_ge h,ih hT]
    · have hf : L.filter (fun e' => decide (T e' ≤ a)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x hx
        simp [show ¬T x ≤ a from fun hx' => h ((ht x hx).trans hx')]
      simp [List.filter_cons,h,lt_of_not_ge h,hf] at ih ⊢
      exact ih hT

theorem repair_tape_split_at (u : RepairTape n) (s : ℝ) :
    inclusiveEdgePrefix s u ++ (sortedOfferEdges u).filter (fun e => decide (s < (u e).1)) =
      sortedOfferEdges u := by
  exact repair_filter_time_partition _ _ _ ((sortedOfferEdges_order u).imp (by
    intro a b h
    have H : (u a).1 < (u b).1 ∨ (u a).1 = (u b).1 ∧ edgeCod (CompleteEdge n) a < edgeCod (CompleteEdge n) b := by
      simpa [sortedKeyOrder,offerClockKeys,Prod.Lex.toLex_lt_toLex] using h
    exact H.elim le_of_lt (fun h => h.1.le)))

theorem repair_future_tape_split (u : RepairTape n) {a b : ℝ} (hab : a ≤ b) :
    (sortedOfferEdges u).filter (fun e => decide (a < (u e).1 ∧ (u e).1 ≤ b)) ++
      (sortedOfferEdges u).filter (fun e => decide (b < (u e).1)) =
        (sortedOfferEdges u).filter (fun e => decide (a < (u e).1)) := by
  have H := congrArg (fun L : List (CompleteEdge n) => L.filter (fun e => decide (a < (u e).1)))
    (repair_tape_split_at u b)
  dsimp only at H
  rw [List.filter_append] at H
  convert H using 1
  rw [inclusiveEdgePrefix,List.filter_filter,List.filter_filter]
  congr 1
  · apply List.filter_congr
    intro e _
    by_cases h1 : a < (u e).1 <;> by_cases h2 : (u e).1 ≤ b <;> simp [h1,h2]
  · apply List.filter_congr
    intro e _
    by_cases h1 : b < (u e).1
    · simp [h1,hab.trans_lt h1]
    · simp [h1]

#print axioms repair_future_tape_split
