import AABRepairCostActual
import AABRepairMain
open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators Interval Topology
noncomputable section
namespace AABFluid
open Classical
variable {n : ℕ}
set_option maxHeartbeats 1500000
local instance : MeasurableSpace (SimpleGraph (Fin n)) := ⊤

theorem actualDyadicRepair_trees_expected
    {J : ℕ} {η : ℝ} (hn : 2 ≤ n) (hη : 0 < η) (hη1 : η ≤ 1)
    (hscale : ∀ j≤J, 80*Real.log n ≤ decayWidth η j*n)
    (hprice : ∀ j≤J,stagePrice n η (1/16) j≤1)
    (hJ : J+1≤n) (hpow : (2:ℝ)^J≤n) (hpow' : (n:ℝ)≤((2:ℝ)^J)^2)
    (B : RepairTape n → SimpleGraph (Fin n)) (hB : Measurable B)
    (hBpast : ∀ j u, B (currentOffers (repairStageTime η j) u) = B u)
    (hstart : ∀ u, (B u ⊔ repairUnseenGraph (repairStageTime η 0) u).Connected)
    (hForest : ∀ u, (B u).IsAcyclic) :
    let A (j : ℕ) (u : RepairTape n) := calculatedRepairA η (1/16) (B u) u j
    (∀ u, (runStage ⊥ (A J u) ((repairEndOffers (repairStageTime η J) u).map PaidOffer.offer)).IsTree) ∧
    (∫ u, (∑ j ∈ Finset.range J, stageSpend (repairUnseenGraph (repairStageTime η (j+1)) u)
        (A j u) (actualRepairOrders n η (1/16) j u)) +
      stageSpend ⊥ (A J u) (repairEndOffers (repairStageTime η J) u) ∂genuineMarkedArrival (CompleteEdge n))
      ≤ cStar*(∫ u,residual (B u) ∂genuineMarkedArrival (CompleteEdge n))/(n*η) + costError η n := by
  let μ := genuineMarkedArrival (CompleteEdge n)
  let A (j : ℕ) (u : RepairTape n) := calculatedRepairA η (1/16) (B u) u j
  have hA (j) : Measurable (A j) := calculatedRepairA_meas B hB j
  have hCost (j) (_ : j < J) :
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
  let T := actualGenuineRepair (show 0<n by omega) hη hη1 (q:=1/16)
    (by norm_num) (by norm_num) hprice B hB hBpast hstart hCost hEnd
  constructor
  · exact fun u => finished_tree T u (hForest u)
  · have H := expected_repair_with_uniform_vanishing_error μ hn hη hscale
      (fun j hj => hprice j hj.le) hJ hpow hpow' T
    unfold totalCost at H
    change (∫ u, (∑ j ∈ Finset.range J, stageSpend (actualRepairStageSchedule η J (j+1) u)
        (A j u) (actualRepairOrders n η (1/16) j u)) +
      stageSpend ⊥ (A J u) (repairEndOffers (repairStageTime η J) u) ∂μ) ≤ _ at H
    convert H using 1
    congr 1
    funext u
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [actualRepairStageSchedule, if_pos (show j+1 ≤ J from Finset.mem_range.mp hj)]

#print axioms actualDyadicRepair_trees_expected
