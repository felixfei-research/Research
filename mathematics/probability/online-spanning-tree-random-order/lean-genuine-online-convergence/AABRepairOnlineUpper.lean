import AABRepairDecisionSpent
open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators Interval Topology
noncomputable section
namespace AABFluid
open Classical
variable {n : ℕ}
local instance : MeasurableSpace (Option (Fin n)) := ⊤
set_option maxHeartbeats 1300000

theorem trueSpanningExpectedCosts_bddBelow (n : ℕ) : BddBelow (trueSpanningExpectedCosts n) := by
  refine ⟨0,?_⟩
  rintro _ ⟨D,_,rfl⟩
  apply integral_nonneg_of_ae
  filter_upwards [actual_offer_coordinates_support n] with u hw
  unfold shadowTotal
  apply Finset.sum_nonneg
  intro e he
  unfold shadowPaidAmount
  split
  · exact (hw e).1
  · exact le_rfl

theorem trueSpanning_repair_upper {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∀ᶠ n : ℕ in atTop, (trueSpanningExpectedCosts n).Nonempty ∧
      ∀ (K : ℕ), 1 ≤ K → ∀ (M : ℝ), 0 ≤ M →
       trueSpanningExpectedValue n ≤ genuineAuxiliaryValue K n M (1-η) (cStar/η) +
         cStar/(η*(K+1)) + costError η n + (n:ℝ)*(2*(n:ℝ)⁻¹^4) := by
  filter_upwards [eventually_ge_atTop (1:ℕ),genuineChronologicalRepair_tree_cost hη hη1] with n hn hN
  have hn0 : 0<n := hn
  obtain ⟨J,hJ⟩ := hN
  let μ := genuineMarkedArrival (CompleteEdge n)
  have hReal (K : ℕ) (hK : 1 ≤ K) (M : ℝ) (hM : 0 ≤ M) (D : Decision n) (hD : ∀ e, Measurable (D e)) :
      let D' := actualSafeguardDecision η (1/16) J K M D
      trueSpanningPolicy D' ∧
      (∫ u, shadowTotal D' u ∂μ) ≤ (∫ u, originalGenuineAuxiliaryCost K M (1-η) (cStar/η) D u ∂μ) +
        cStar/(η*(K+1)) + costError η n + (n:ℝ)*(2*(n:ℝ)⁻¹^4) := by
    let D' := actualSafeguardDecision η (1/16) J K M D
    have H := hJ K hK M hM D hD
    refine ⟨⟨actualSafeguardDecision_measurable η (1/16) J K M D hD,?_⟩,?_⟩
    · filter_upwards [marked_clock_support (CompleteEdge n),actual_offer_coordinates_support n,
        actual_marked_times_distinct (E:=CompleteEdge n)] with u ht hw hd
      have hEq := (exactSafeguard_fullReplay η (1/16) J K M D u hn0
        (fun e => (ht e).2) (fun e => (hw e).2) hd).2
      exact hEq.symm ▸ (H.1 u).1
    · have hEq : (fun u => stageSpend ⊥ ⊥ (wholeChronologicalOffers η (1/16) J K M D u)) =ᵐ[μ]
          shadowTotal D' := by
        filter_upwards [marked_clock_support (CompleteEdge n),actual_offer_coordinates_support n,
          actual_marked_times_distinct (E:=CompleteEdge n)] with u ht hw hd
        exact safeguardSpend_chronological_equals_shadow η (1/16) J K M D u hn0
          (fun e => (ht e).2) hw hd
      have he := integral_congr_ae hEq
      exact he ▸ H.2
  have hNo : (trueSpanningExpectedCosts n).Nonempty := by
    let D : Decision n := fun _ _ => false
    let D' := actualSafeguardDecision η (1/16) J 1 0 D
    exact ⟨_,D',(hReal 1 le_rfl 0 le_rfl D (fun _ => measurable_const)).1,rfl⟩
  refine ⟨hNo,?_⟩
  intro K hK M hM
  let A := cStar/η
  let B := cStar/(η*(K+1)) + costError η n + (n:ℝ)*(2*(n:ℝ)⁻¹^4)
  have hne : (genuineAuxiliaryCosts K n M (1-η) A).Nonempty :=
    ⟨_,fun _ _ => false,fun _ => measurable_const,rfl⟩
  have HH : trueSpanningExpectedValue n - B ≤ genuineAuxiliaryValue K n M (1-η) A := by
    apply le_csInf hne
    rintro _ ⟨D,hD,rfl⟩
    obtain ⟨hD',hC⟩ := hReal K hK M hM D hD
    have hle : trueSpanningExpectedValue n ≤
        ∫ u, shadowTotal (actualSafeguardDecision η (1/16) J K M D) u ∂μ :=
      csInf_le (trueSpanningExpectedCosts_bddBelow n) ⟨_,hD',rfl⟩
    exact sub_le_iff_le_add.mpr (hle.trans (by simpa [B,A,add_assoc] using hC))
  exact (sub_le_iff_le_add.mp HH).trans_eq (by dsimp [B,A]; ring)

#print axioms trueSpanning_repair_upper
