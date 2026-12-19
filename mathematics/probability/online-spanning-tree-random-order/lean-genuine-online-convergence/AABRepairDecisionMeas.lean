import AABRepairDecisionPath
open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators Interval Topology
noncomputable section
namespace AABFluid
open Classical
variable {n : ℕ}
set_option maxHeartbeats 1400000
local instance : MeasurableSpace (SimpleGraph (Fin n)) := ⊤
local instance : MeasurableSingletonClass (SimpleGraph (Fin n)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩
local instance : MeasurableSpace (List (Offer (Fin n))) := ⊤
local instance : MeasurableSingletonClass (List (Offer (Fin n))) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩
local instance : MeasurableSpace (List (CompleteEdge n × Bool)) := ⊤
local instance : MeasurableSingletonClass (List (CompleteEdge n × Bool)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩
local instance : Finite (Offer (Fin n)) := Finite.of_injective
    (fun o => (o.x,o.y,o.cheap)) (by
      rintro ⟨x,y,h,c⟩ ⟨x',y',h',c'⟩ H
      cases H
      rfl)
local instance : MeasurableSpace (Option (Fin n)) := ⊤

theorem tapeClock_measurable (e : CompleteEdge n) : Measurable (fun u : RepairTape n => (u e).1) :=
  measurable_fst.comp (measurable_pi_apply e)

theorem tapeWeight_measurable (e : CompleteEdge n) : Measurable (fun u : RepairTape n => boundedRepairWeight (u e).2) :=
  measurable_const.max (measurable_const.min (measurable_snd.comp (measurable_pi_apply e)))

theorem reservedRepairFlag_measurable (η q : ℝ) (e : CompleteEdge n) (j r : ℕ) :
    Measurable (fun u : RepairTape n => reservedRepairFlag η q u e j r) := by
  induction r generalizing j with
  | zero => exact measurable_const
  | succ r ih =>
    let S : Set (RepairTape n) := {u | (u e).1 ≤ repairStageTime η (j+1)}
    let Q : Set (RepairTape n) := {u | boundedRepairWeight (u e).2 ≤ stagePrice n η q j}
    have hS : MeasurableSet S := measurableSet_le (tapeClock_measurable e) measurable_const
    have hQ : MeasurableSet Q := measurableSet_le (tapeWeight_measurable e) measurable_const
    have hc : Measurable (Q.piecewise (fun _ => true) (fun _ => false)) :=
      measurable_const.piecewise hQ measurable_const
    have H : Measurable (S.piecewise (Q.piecewise (fun _ => true) (fun _ => false))
      (fun u => reservedRepairFlag η q u e (j+1) r)) := hc.piecewise hS (ih _)
    convert H using 1

theorem wholeRepairFlag_measurable (η q : ℝ) (J K : ℕ) (M : ℝ) (D : Decision n)
    (hD : ∀ e, Measurable (D e)) (e : CompleteEdge n) :
    Measurable (fun u : RepairTape n => wholeRepairFlag η q J K M D u e) := by
  let S : Set (RepairTape n) := {u | (u e).1 ≤ repairStageTime η 0}
  have hS : MeasurableSet S := measurableSet_le (tapeClock_measurable e) measurable_const
  have H : Measurable (S.piecewise (fun u => realEarlyBuy K M D u e)
      (fun u => reservedRepairFlag η q u e 0 J)) :=
    (realEarlyBuy_meas K M D hD e).piecewise hS (reservedRepairFlag_measurable η q e 0 J)
  convert H using 1

theorem repairUnseenGraph_moving_measurable (a : RepairTape n → ℝ) (ha : Measurable a) :
    Measurable (fun u => repairUnseenGraph (a u) u) := by
  apply measurable_to_countable'
  intro G
  let Q (v : Fin n × Fin n) : Set (RepairTape n) := {u | (repairUnseenGraph (a u) u).Adj v.1 v.2}
  have hm (v : Fin n × Fin n) : MeasurableSet (Q v) := by
    by_cases hne : v.1≠v.2
    · have H : Q v = {u | a u < (u (canonicalCompleteEdge v.1 v.2 hne)).1} := by
        ext u; exact repairUnseenGraph_edges _ _ _ _ hne
      rw [H]
      exact measurableSet_lt ha (tapeClock_measurable _)
    · have H : Q v = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun _ h => hne (SimpleGraph.ne_of_adj _ h))
      rw [H]
      exact MeasurableSet.empty
  have H : (fun u => repairUnseenGraph (a u) u) ⁻¹' {G} =
      ⋂ v : Fin n × Fin n, if G.Adj v.1 v.2 then Q v else (Q v)ᶜ := by
    ext u
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter]
    constructor
    · intro hu v
      by_cases h : G.Adj v.1 v.2
      · simp only [if_pos h,Q,Set.mem_setOf_eq]
        exact hu.symm ▸ h
      · simp only [if_neg h,Q,Set.mem_compl_iff,Set.mem_setOf_eq]
        exact hu.symm ▸ h
    · intro hu
      apply SimpleGraph.ext
      funext x y
      apply propext
      specialize hu (x,y)
      by_cases h : G.Adj x y
      · simp [h,Q] at hu
        exact iff_of_true hu h
      · simp [h,Q] at hu
        exact iff_of_false hu h
  rw [H]
  exact MeasurableSet.iInter (fun v => by split; exact hm v; exact (hm v).compl)

theorem wholeRepairBefore_offers_measurable (η q : ℝ) (J K : ℕ) (M : ℝ) (D : Decision n)
    (hD : ∀ e, Measurable (D e)) (e : CompleteEdge n) :
    Measurable (fun u : RepairTape n => (wholeRepairBefore η q J K M D (u e).1 u).map PaidOffer.offer) := by
  let keep (i : CompleteEdge n) (u : RepairTape n) := (u i).1 < (u e).1
  let cheap (i : CompleteEdge n) (u : RepairTape n) := wholeRepairFlag η q J K M D u i = true
  have hk (i) : MeasurableSet {u | keep i u} :=
    measurableSet_lt (tapeClock_measurable i) (tapeClock_measurable e)
  have hc (i) : MeasurableSet {u | cheap i u} :=
    (wholeRepairFlag_measurable η q J K M D hD i) (measurableSet_singleton true)
  have hg := (measurable_of_countable (fun L : List (CompleteEdge n × Bool) =>
      L.map (fun (e,b) => completeEdgeOffer e b))).comp (actualRepairSkeleton_measurable keep cheap hk hc)
  simpa [actualRepairSkeleton,keep,cheap,wholeRepairBefore,repairPaidOffer,prefixOfferEdges,List.map_map,
    Function.comp_def,decide_eq_true_eq] using hg

theorem safeguardBeforeGraph_measurable (η q : ℝ) (J K : ℕ) (M : ℝ) (D : Decision n)
    (hD : ∀ e, Measurable (D e)) (e : CompleteEdge n) :
    Measurable (safeguardBeforeGraph η q J K M D e) := by
  let f (p : SimpleGraph (Fin n) × List (Offer (Fin n))) :=
    runStage (p.1 ⊔ singletonEdge e.val.1 e.val.2) ⊥ p.2
  let g (u : RepairTape n) : SimpleGraph (Fin n) × List (Offer (Fin n)) :=
    (repairUnseenGraph (u e).1 u,(wholeRepairBefore η q J K M D (u e).1 u).map PaidOffer.offer)
  have hg : Measurable g :=
    (repairUnseenGraph_moving_measurable _ (tapeClock_measurable e)).prodMk
      (wholeRepairBefore_offers_measurable η q J K M D hD e)
  change Measurable (f ∘ g)
  exact (measurable_of_countable f).comp hg

theorem safeguardBuy_measurable (η q : ℝ) (J K : ℕ) (M : ℝ) (D : Decision n)
    (hD : ∀ e, Measurable (D e)) (e : CompleteEdge n) :
    Measurable (safeguardBuy η q J K M D e) := by
  let f (p : SimpleGraph (Fin n) × SimpleGraph (Fin n) × Bool) :=
    decide (¬p.1.Reachable e.val.1 e.val.2 ∧ (p.2.2 = true ∨ ¬(p.1 ⊔ p.2.1).Connected))
  exact (measurable_of_countable f).comp
    ((safeguardBeforeGraph_measurable η q J K M D hD e).prodMk
      ((repairUnseenGraph_moving_measurable _ (tapeClock_measurable e)).prodMk
        (wholeRepairFlag_measurable η q J K M D hD e)))

theorem actualSafeguardDecision_measurable (η q : ℝ) (J K : ℕ) (M : ℝ) (D : Decision n)
    (hD : ∀ e, Measurable (D e)) (e : CompleteEdge n) :
    Measurable (actualSafeguardDecision η q J K M D e) :=
  (safeguardBuy_measurable η q J K M D hD e).comp
    ((restoreCurrentOffer_measurable e).comp
      (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_snd)))))

#print axioms actualSafeguardDecision_measurable
