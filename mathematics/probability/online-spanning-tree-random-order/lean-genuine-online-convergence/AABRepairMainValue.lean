import AABRepairValueBound
open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators Interval Topology
noncomputable section
namespace AABFluid
local instance {n : ℕ} : MeasurableSpace (Option (Fin n)) := ⊤

theorem actualRepairedPolicy_upper_value {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∃ J : ℕ, ∀ (K : ℕ) (hK : 1 ≤ K) (M : ℝ) (hM : 0 ≤ M) (D : Decision n),
        (∀ e, Measurable (D e)) →
    let μ := genuineMarkedArrival (CompleteEdge n)
    let h := 1 - η
    let B (u : RepairTape n) := actualEarlyProtectedGraph h u (realEarlyBuy K M D u)
    let A (j : ℕ) (u : RepairTape n) := calculatedRepairA η (1/16) (B u) u j
    (∀ u, (runStage ⊥ (A J u) ((repairEndOffers (repairStageTime η J) u).map PaidOffer.offer)).IsTree) ∧
    (∫ u, earlySpend h (realEarlyBuy K M D) u ∂μ) +
      (∫ u, (∑ j ∈ Finset.range J, stageSpend (repairUnseenGraph (repairStageTime η (j+1)) u)
        (A j u) (actualRepairOrders n η (1/16) j u)) +
      stageSpend ⊥ (A J u) (repairEndOffers (repairStageTime η J) u) ∂μ)
      ≤ (∫ u,originalGenuineAuxiliaryCost K M h (cStar/η) D u ∂μ) + cStar/(η*(K+1)) +
        costError η n + (n:ℝ)*(2*(n:ℝ)⁻¹^4) := by
  filter_upwards [eventually_ge_atTop (2:ℕ),fixed_reserve_dyadic hη hη1,
    actualSelectedPolicy_repair_eventually hη hη1] with n hn hex hs
  obtain ⟨J',hscale,_⟩ := hex
  have hlarge : 80*Real.log n ≤ η*n := by
    simpa [decayWidth] using hscale 0 (Nat.zero_le J')
  obtain ⟨J,hJ⟩ := hs
  refine ⟨J,?_⟩
  intro K hK M hM D hD
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have H := hJ K M D hD
  refine ⟨H.1,?_⟩
  have hEarly := actualEarly_spend_expected hn hη hη1 hlarge hM K D hD
  have hTerm := early_expected_terminal_comparison hη hM K hK D hD
  linarith only [H.2,hEarly,hTerm]

#print axioms actualRepairedPolicy_upper_value
