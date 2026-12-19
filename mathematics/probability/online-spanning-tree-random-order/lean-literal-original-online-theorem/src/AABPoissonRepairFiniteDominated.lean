import AABPoissonPhysicalRepairSplice
open MeasureTheory ProbabilityTheory Set Filter Finset Function OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 700000

theorem repairChronoReplay_append {n : ℕ} (c : CheapPhysicalOffer n→ℝ)
    (G : SimpleGraph (Fin n)) (L M : List (CheapPhysicalOffer n)) :
    let a := repairChronoReplay c G L
    let b := repairChronoReplay c a.1 M
    repairChronoReplay c G (L++M) = (b.1,a.2+b.2) := by
  induction L generalizing G with
  | nil => simp [repairChronoReplay]
  | cons z zs ih =>
    by_cases H : repairOfferEligible G z
    · simp only [List.cons_append,repairChronoReplay,if_pos H]
      rw [ih (repairOfferMerge G z)]
      simp only
      rw [add_assoc]
    · simp only [List.cons_append,repairChronoReplay,if_neg H]
      exact ih G

theorem repairChronoReplay_cost_nonneg {n : ℕ} (c : CheapPhysicalOffer n→ℝ)
    (G : SimpleGraph (Fin n)) (L : List (CheapPhysicalOffer n)) (h : ∀ z∈L,0≤c z) :
    0 ≤ (repairChronoReplay c G L).2 := by
  induction L generalizing G with
  | nil => exact le_rfl
  | cons z zs ih =>
    have h' : ∀ z∈zs,0≤c z := fun z hz => h z (List.mem_cons_of_mem _ hz)
    by_cases H : repairOfferEligible G z
    · simpa only [repairChronoReplay,if_pos H] using
        add_nonneg (h z List.mem_cons_self) (ih (repairOfferMerge G z) h')
    · simpa only [repairChronoReplay,if_neg H] using ih G h'

theorem actual_raw_finite_repair_cost_le_stopped {n : ℕ} (b m : ℕ)
    (G : SimpleGraph (Fin n)) (p : RawRepairTape n) (hs : stoppedRepairSuccessful b G p)
    (hp : ∀ j,0≤(p j).2.2.2) :
    (repairChronoReplay (repairNormalizedPrice n) G (rawAbsoluteRepairList p m)).2 ≤
      stoppedRepairCost b G p := by
  let l := stoppedRepairConsumed b G p
  have H := actual_raw_repair_replay_stabilizes b G p hs (m+l) (by omega)
  rw [rawAbsoluteRepairList_add,repairChronoReplay_append] at H
  let c := repairNormalizedPrice n
  let L := List.ofFn (fun i : Fin l => rawAbsoluteRepairOffer p (m+i.val))
  have hc : ∀ z∈L,0≤c z := by
    intro z hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    exact mul_nonneg (Real.exp_nonneg _) (mul_nonneg (by positivity) (hp _))
  have hN := repairChronoReplay_cost_nonneg c
    (repairChronoReplay c G (rawAbsoluteRepairList p m)).1 L hc
  have hc' := congrArg Prod.snd H
  change (repairChronoReplay c G (rawAbsoluteRepairList p m)).2 +
    (repairChronoReplay c (repairChronoReplay c G (rawAbsoluteRepairList p m)).1 L).2 =
      stoppedRepairCost b G p at hc'
  linarith only [hc',hN]

#print axioms actual_raw_finite_repair_cost_le_stopped
end AABFluid
