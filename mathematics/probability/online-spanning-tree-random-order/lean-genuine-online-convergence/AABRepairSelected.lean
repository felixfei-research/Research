import AABRepairEarlyPolicy
open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators Interval Topology
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1500000
local instance {n : ℕ} : MeasurableSpace (Option (Fin n)) := ⊤

theorem actualSelectedPolicy_repair_eventually {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∃ J : ℕ, ∀ (K : ℕ) (M : ℝ) (D : Decision n),
        (∀ e, Measurable (D e)) →
    let μ := genuineMarkedArrival (CompleteEdge n)
    let h := 1 - η
    let B (u : RepairTape n) := actualEarlyProtectedGraph h u (realEarlyBuy K M D u)
    let A (j : ℕ) (u : RepairTape n) := calculatedRepairA η (1/16) (B u) u j
    (∀ u, (runStage ⊥ (A J u) ((repairEndOffers (repairStageTime η J) u).map PaidOffer.offer)).IsTree) ∧
    (∫ u, (∑ j ∈ Finset.range J, stageSpend (repairUnseenGraph (repairStageTime η (j+1)) u)
        (A j u) (actualRepairOrders n η (1/16) j u)) +
      stageSpend ⊥ (A J u) (repairEndOffers (repairStageTime η J) u) ∂μ)
      ≤ cStar*(∫ u,residual (B u) ∂μ)/(n*η) + costError η n := by
  have hnat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : ∀ᶠ n : ℕ in atTop, choosePrice (1/16)/80 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp hnat).eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop (2:ℕ),fixed_reserve_dyadic hη hη1,hlog] with n hn hex hl
  obtain ⟨J,hscale,_,hJ,hpow,hpow'⟩ := hex
  have hprice (j) (hj : j≤J) : stagePrice n η (1/16) j ≤ 1 := by
    have hp : 0 < decayWidth η j := by unfold decayWidth; positivity
    have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
    unfold stagePrice
    apply (div_le_iff₀ (mul_pos hn0 hp)).mpr
    have hh := hscale j hj
    linarith
  refine ⟨J,?_⟩
  intro K M D hD
  let h := 1 - η
  let B (u : RepairTape n) := actualEarlyProtectedGraph h u (realEarlyBuy K M D u)
  letI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have he : repairStageTime η 0 = h := by simp [repairStageTime,decayWidth,h]
  have hBpast (j) (u : RepairTape n) : B (currentOffers (repairStageTime η j) u) = B u := by
    have hj : h ≤ repairStageTime η j := he ▸ repairStageTime_mono hη.le (Nat.zero_le j)
    have hj1 := (repairStageTime_lt_one hη j).le
    exact actualEarlyProtectedGraph_current (realEarlyBuy K M D) u hj hj1
      (fun e he' => realEarlyBuy_current K M D u e hj1 (he'.trans hj))
  have hStart (u : RepairTape n) : (B u ⊔ repairUnseenGraph (repairStageTime η 0) u).Connected := by
    rw [he]
    exact actualEarlyProtectedGraph_with_unseen_connected h u (realEarlyBuy K M D u)
  have hForest (u : RepairTape n) : (B u).IsAcyclic :=
    stage_forest _ _ _ SimpleGraph.isAcyclic_bot
  exact actualDyadicRepair_trees_expected hn hη hη1 hscale hprice hJ hpow hpow' B
    (actualEarlyProtectedGraph_meas (realEarlyBuy K M D) (realEarlyBuy_meas K M D hD))
    hBpast hStart hForest

#print axioms actualSelectedPolicy_repair_eventually
