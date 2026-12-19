import AABRepairEarly
import AABRepairGraphMeas
open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators Interval Topology
noncomputable section
namespace AABFluid
open Classical
variable {n : ℕ}

theorem repairStageOffers_as_prefix (a b p : ℝ) (u : OfferSample (CompleteEdge n)) :
    repairStageOffers a b p u =
    ((inclusiveEdgePrefix b u).filter fun e => decide (a < (u e).1)).map
      (repairPaidOffer u (fun e => decide (boundedRepairWeight (u e).2 ≤ p))) := by
  unfold repairStageOffers inclusiveEdgePrefix
  congr 1
  rw [List.filter_filter]
  apply List.filter_congr
  intro e _
  by_cases h : a < (u e).1 <;> by_cases k : (u e).1 ≤ b <;> simp [h,k]

theorem repairStageOffers_current (u : OfferSample (CompleteEdge n)) {a b t p : ℝ}
    (hbt : b ≤ t) (ht : t ≤ 1) :
    repairStageOffers a b p (currentOffers t u) = repairStageOffers a b p u := by
  rw [repairStageOffers_as_prefix,repairStageOffers_as_prefix,inclusiveEdgePrefix_current u hbt ht]
  have hm (e) (he : e ∈ inclusiveEdgePrefix b u) : currentOffers t u e = u e := by
    have hh : (u e).1 ≤ b := of_decide_eq_true (List.mem_filter.mp he).2
    simp [currentOffers,hh.trans hbt]
  have hL : ((inclusiveEdgePrefix b u).filter fun e => decide (a < (currentOffers t u e).1)) =
    ((inclusiveEdgePrefix b u).filter fun e => decide (a < (u e).1)) := by
    apply List.filter_congr
    intro e he
    rw [hm e he]
  rw [hL]
  apply List.map_congr_left
  intro e he
  rw [repairPaidOffer,repairPaidOffer,hm e (List.mem_of_mem_filter he)]

theorem actualStageGraph_current (u : OfferSample (CompleteEdge n)) {a b t p : ℝ}
    (hbt : b ≤ t) (ht : t ≤ 1) (A : SimpleGraph (Fin n)) :
    actualStageGraph a b p A (currentOffers t u) = actualStageGraph a b p A u := by
  unfold actualStageGraph
  rw [repairUnseenGraph_current u hbt ht, repairStageOffers_current u hbt ht]

#print axioms actualStageGraph_current

theorem decayWidth_next (η : ℝ) (j : ℕ) : decayWidth η (j+1) = decayWidth η j / 2 := by
  simp only [decayWidth,pow_succ]
  ring

theorem repairStageTime_mono {η : ℝ} (hη : 0 ≤ η) :
    Monotone (repairStageTime η) := by
  apply monotone_nat_of_le_succ
  intro j
  have hs : 0 ≤ decayWidth η j := by unfold decayWidth; positivity
  simp only [repairStageTime,decayWidth_next]
  linarith

theorem repairStageTime_lt_one {η : ℝ} (hη : 0 < η) (j) :
    repairStageTime η j < 1 := by
  have hs : 0 < decayWidth η j := by unfold decayWidth; positivity
  unfold repairStageTime
  linarith

theorem repairStageMarkMass {η : ℝ} (hη : 0 < η) (q : ℝ) (j : ℕ) :
    (repairStageTime η (j+1) - repairStageTime η j) * stagePrice n η q j /
      (1 - repairStageTime η j) = choosePrice q / (2 * n * decayWidth η j) := by
  have hs : 0 < decayWidth η j := by unfold decayWidth; positivity
  have hδ : (repairStageTime η (j+1) - repairStageTime η j) = decayWidth η j / 2 := by
    simp only [repairStageTime,decayWidth_next]; ring
  rw [hδ]
  have hT : 1 - repairStageTime η j = decayWidth η j := by unfold repairStageTime; ring
  rw [hT]
  unfold stagePrice
  by_cases hn : n=0
  · simp [hn]
  · have hn0 : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    field_simp [hs.ne',hn0]
    <;> ring

theorem actualCalculatedRepair_current {η q : ℝ} (hη : 0 ≤ η)
    (B : OfferSample (CompleteEdge n) → SimpleGraph (Fin n))
    (u : OfferSample (CompleteEdge n)) (j : ℕ) {t : ℝ}
    (hjt : repairStageTime η j ≤ t) (ht : t ≤ 1)
    (hB : B (currentOffers t u) = B u) :
    calculatedRepairA η q (B (currentOffers t u)) (currentOffers t u) j =
      calculatedRepairA η q (B u) u j := by
  induction j with
  | zero => exact hB
  | succ j ih =>
    rw [calculatedRepairA,calculatedRepairA,ih ((repairStageTime_mono hη (Nat.le_succ j)).trans hjt),
      repairUnseenGraph_current _ hjt ht,repairStageOffers_current _ hjt ht]

#print axioms actualCalculatedRepair_current
