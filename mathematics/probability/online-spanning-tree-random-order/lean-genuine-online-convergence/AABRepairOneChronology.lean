import AABRepairTapeOrder
open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators Interval Topology
noncomputable section
namespace AABFluid
open Classical
variable {n : ℕ}
set_option maxHeartbeats 1500000

def reservedRepairFlag (η q : ℝ) (u : RepairTape n) (e : CompleteEdge n) :
    ℕ → ℕ → Bool
  | _,0 => false
  | j,r+1 => if (u e).1 ≤ repairStageTime η (j+1) then
      decide (boundedRepairWeight (u e).2 ≤ stagePrice n η q j)
    else reservedRepairFlag η q u e (j+1) r

def wholeRepairFlag (η q : ℝ) (J K : ℕ) (M : ℝ) (D : Decision n) (u : RepairTape n)
    (e : CompleteEdge n) : Bool :=
  if (u e).1 ≤ repairStageTime η 0 then realEarlyBuy K M D u e else
    reservedRepairFlag η q u e 0 J

def reservedChronologicalOffers (η q : ℝ) (j r : ℕ) (u : RepairTape n) :
    List (PaidOffer (Fin n)) :=
  ((sortedOfferEdges u).filter fun e => decide (repairStageTime η j < (u e).1)).map
    (repairPaidOffer u (fun e => reservedRepairFlag η q u e j r))

def wholeChronologicalOffers (η q : ℝ) (J K : ℕ) (M : ℝ) (D : Decision n) (u : RepairTape n) :
    List (PaidOffer (Fin n)) :=
  (sortedOfferEdges u).map (repairPaidOffer u (wholeRepairFlag η q J K M D u))

theorem reservedChronologicalOffers_zero (η q : ℝ) (j : ℕ) (u : RepairTape n) :
    reservedChronologicalOffers η q j 0 u = repairEndOffers (repairStageTime η j) u := rfl

theorem reservedChronologicalOffers_succ {η : ℝ} (hη : 0 ≤ η) (q : ℝ) (j r : ℕ) (u : RepairTape n) :
    reservedChronologicalOffers η q j (r+1) u =
      actualRepairOrders n η q j u ++ reservedChronologicalOffers η q (j+1) r u := by
  unfold reservedChronologicalOffers actualRepairOrders repairStageOffers
  rw [← repair_future_tape_split u (repairStageTime_mono hη (Nat.le_succ j)),List.map_append]
  congr 1
  · apply List.map_congr_left
    intro e he
    have hh := (of_decide_eq_true (List.mem_filter.mp he).2 :
      repairStageTime η j < (u e).1 ∧ (u e).1 ≤ repairStageTime η (j+1))
    simp [repairPaidOffer,reservedRepairFlag,hh.2]
  · apply List.map_congr_left
    intro e he
    have hh := (of_decide_eq_true (List.mem_filter.mp he).2 :
      repairStageTime η (j+1) < (u e).1)
    simp [repairPaidOffer,reservedRepairFlag,not_le_of_gt hh]

theorem wholeChronologicalOffers_split (η q : ℝ) (J K : ℕ) (M : ℝ) (D : Decision n) (u : RepairTape n) :
    wholeChronologicalOffers η q J K M D u =
      repairEarlyOffers (repairStageTime η 0) u (realEarlyBuy K M D u) ++
      reservedChronologicalOffers η q 0 J u := by
  unfold wholeChronologicalOffers reservedChronologicalOffers
  conv_lhs => rw [← repair_tape_split_at u (repairStageTime η 0)]
  rw [List.map_append]
  congr 1
  · apply List.map_congr_left
    intro e he
    have hh := (of_decide_eq_true (List.mem_filter.mp he).2 : (u e).1 ≤ repairStageTime η 0)
    simp [repairPaidOffer,wholeRepairFlag,hh]
  · apply List.map_congr_left
    intro e he
    have hh := (of_decide_eq_true (List.mem_filter.mp he).2 : repairStageTime η 0 < (u e).1)
    simp [repairPaidOffer,wholeRepairFlag,not_le_of_gt hh]

theorem reservedChronologicalOffers_graph (η q : ℝ) (j r : ℕ) (u : RepairTape n) :
    OfferGraph ((reservedChronologicalOffers η q j r u).map PaidOffer.offer) =
      repairUnseenGraph (repairStageTime η j) u := by
  apply SimpleGraph.ext
  funext x y
  apply propext
  unfold reservedChronologicalOffers repairUnseenGraph repairEndOffers
  rw [graph_membership_offers_from_edges,graph_membership_offers_from_edges]

#print axioms reservedChronologicalOffers_succ
#print axioms wholeChronologicalOffers_split

theorem reservedChronological_run {η : ℝ} (hη : 0 ≤ η) (q : ℝ) (B : SimpleGraph (Fin n))
    (u : RepairTape n) (j r : ℕ) :
    runStage ⊥ (calculatedRepairA η q B u j) ((reservedChronologicalOffers η q j r u).map PaidOffer.offer) =
      runStage ⊥ (calculatedRepairA η q B u (j+r))
        ((repairEndOffers (repairStageTime η (j+r)) u).map PaidOffer.offer) := by
  induction r generalizing j with
  | zero => rfl
  | succ r ih =>
    rw [reservedChronologicalOffers_succ hη,List.map_append,repairRunStage_append,bot_sup_eq,
      reservedChronologicalOffers_graph]
    change runStage ⊥ (calculatedRepairA η q B u (j+1)) _ = _
    rw [ih]
    simp only [Nat.add_assoc, Nat.add_comm 1 r]

theorem reservedChronological_spend {η : ℝ} (hη : 0 ≤ η) (q : ℝ) (B : SimpleGraph (Fin n))
    (u : RepairTape n) (j r : ℕ) :
    let A := calculatedRepairA η q B u
    stageSpend ⊥ (A j) (reservedChronologicalOffers η q j r u) =
      (∑ k ∈ Finset.range r, stageSpend (repairUnseenGraph (repairStageTime η (j+k+1)) u)
        (A (j+k)) (actualRepairOrders n η q (j+k) u)) +
      stageSpend ⊥ (A (j+r)) (repairEndOffers (repairStageTime η (j+r)) u) := by
  dsimp only
  induction r generalizing j with
  | zero => simp [reservedChronologicalOffers_zero]
  | succ r ih =>
    rw [reservedChronologicalOffers_succ hη,repairStageSpend_append,bot_sup_eq,
      reservedChronologicalOffers_graph]
    have H : runStage (repairUnseenGraph (repairStageTime η (j+1)) u) (calculatedRepairA η q B u j)
      ((actualRepairOrders n η q j u).map PaidOffer.offer) = calculatedRepairA η q B u (j+1) := rfl
    rw [H,ih,Finset.sum_range_succ']
    simp only [Nat.add_zero,Nat.add_assoc,Nat.add_comm 1 r]
    have e (x : ℕ) : j + (1+x) = j+(x+1) := by omega
    simp only [e]
    ring

theorem wholeChronological_run_spend {η : ℝ} (hη : 0 ≤ η) (q : ℝ) (J K : ℕ) (M : ℝ)
    (D : Decision n) (u : RepairTape n) :
    let h := 1-η
    let B := actualEarlyProtectedGraph h u (realEarlyBuy K M D u)
    let A := calculatedRepairA η q B u
    let L := wholeChronologicalOffers η q J K M D u
    runStage ⊥ ⊥ (L.map PaidOffer.offer) =
      runStage ⊥ (A J) ((repairEndOffers (repairStageTime η J) u).map PaidOffer.offer) ∧
    stageSpend ⊥ ⊥ L =
      earlySpend h (realEarlyBuy K M D) u +
      ((∑ j ∈ Finset.range J, stageSpend (repairUnseenGraph (repairStageTime η (j+1)) u)
        (A j) (actualRepairOrders n η q j u)) +
        stageSpend ⊥ (A J) (repairEndOffers (repairStageTime η J) u)) := by
  dsimp only
  rw [wholeChronologicalOffers_split]
  constructor
  · rw [List.map_append,repairRunStage_append,bot_sup_eq,reservedChronologicalOffers_graph]
    have H := reservedChronological_run hη q
      (actualEarlyProtectedGraph (repairStageTime η 0) u (realEarlyBuy K M D u)) u 0 J
    simpa only [calculatedRepairA,Nat.zero_add,actualEarlyProtectedGraph,repairStageTime,decayWidth,
      pow_zero,div_one] using H
  · rw [repairStageSpend_append,bot_sup_eq,reservedChronologicalOffers_graph]
    have H := reservedChronological_spend hη q
      (actualEarlyProtectedGraph (repairStageTime η 0) u (realEarlyBuy K M D u)) u 0 J
    simp only [Nat.zero_add,calculatedRepairA,actualEarlyProtectedGraph,repairStageTime,decayWidth,
      pow_zero,div_one] at H
    have hzero : repairStageTime η 0 = 1-η := by simp [repairStageTime,decayWidth]
    rw [hzero]
    rw [earlySpend]
    congr 1

#print axioms wholeChronological_run_spend

local instance : MeasurableSpace (Option (Fin n)) := ⊤
local instance : MeasurableSpace (SimpleGraph (Fin n)) := ⊤

theorem genuineChronologicalRepair_tree_cost {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∃ J : ℕ, ∀ (K : ℕ) (hK : 1 ≤ K) (M : ℝ) (hM : 0 ≤ M) (D : Decision n),
        (∀ e, Measurable (D e)) →
    let L := wholeChronologicalOffers η (1/16) J K M D
    let μ := genuineMarkedArrival (CompleteEdge n)
    (∀ u, (runStage ⊥ ⊥ ((L u).map PaidOffer.offer)).IsTree) ∧
    (∫ u, stageSpend ⊥ ⊥ (L u) ∂μ) ≤
      (∫ u,originalGenuineAuxiliaryCost K M (1-η) (cStar/η) D u ∂μ) + cStar/(η*(K+1)) +
        costError η n + (n:ℝ)*(2*(n:ℝ)⁻¹^4) := by
  filter_upwards [actualRepairedPolicy_upper_value hη hη1] with n hN
  obtain ⟨J,hJ⟩ := hN
  refine ⟨J,?_⟩
  intro K hK M hM D hD
  let μ := genuineMarkedArrival (CompleteEdge n)
  let h := 1-η
  let B (u : RepairTape n) := actualEarlyProtectedGraph h u (realEarlyBuy K M D u)
  let A (j : ℕ) (u : RepairTape n) := calculatedRepairA η (1/16) (B u) u j
  let Q (u : RepairTape n) := (∑ j ∈ Finset.range J, stageSpend (repairUnseenGraph (repairStageTime η (j+1)) u)
        (A j u) (actualRepairOrders n η (1/16) j u)) +
      stageSpend ⊥ (A J u) (repairEndOffers (repairStageTime η J) u)
  have hB : Measurable B := actualEarlyProtectedGraph_meas _ (realEarlyBuy_meas K M D hD)
  have hA (j) : Measurable (A j) := calculatedRepairA_meas B hB j
  have hCost (j) :
      Integrable (fun u => stageSpend (repairUnseenGraph (repairStageTime η (j+1)) u) (A j u)
        (actualRepairOrders n η (1/16) j u)) μ := by
    apply actualRepairSpend_integrable _ _ _ (actualRepairStageSpend_meas (A j) (hA j))
    intro u o ho
    refine ⟨?_,(repairStageOffers_legal _ _ _ _).1 o ho⟩
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp ho
    exact le_max_left _ _
  have hEnd : Integrable (fun u => stageSpend ⊥ (A J u) (repairEndOffers (repairStageTime η J) u)) μ := by
    apply actualRepairSpend_integrable _ _ _ (actualRepairEndSpend_meas (A J) (hA J))
    intro u o ho
    refine ⟨?_,(repairEndOffers_legal _ _).1 o ho⟩
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp ho
    exact le_max_left _ _
  have hiQ : Integrable Q μ := (integrable_finset_sum _ (fun j _ => hCost j)).add hEnd
  let E := earlySpend h (realEarlyBuy K M D)
  have hiE : Integrable E μ := earlySpend_integrable h _ (realEarlyBuy_meas K M D hD)
  have HS u := wholeChronological_run_spend hη.le (1/16) J K M D u
  have H := hJ K hK M hM D hD
  refine ⟨fun u => (HS u).1.symm ▸ H.1 u,?_⟩
  change (∫ u, stageSpend _ _ _ ∂μ) ≤ _
  rw [show (fun u => stageSpend ⊥ ⊥ (wholeChronologicalOffers η (1/16) J K M D u)) =
      fun u => E u + Q u from funext (fun u => (HS u).2),integral_add hiE hiQ]
  exact H.2

#print axioms genuineChronologicalRepair_tree_cost
