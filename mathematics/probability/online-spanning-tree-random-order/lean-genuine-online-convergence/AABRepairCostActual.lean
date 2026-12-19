import AABRepairAssemble
import AABRepairCostMeas
open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators Interval Topology
noncomputable section
namespace AABFluid
open Classical
variable {n : ℕ}
set_option maxHeartbeats 1000000
local instance : MeasurableSpace (SimpleGraph (Fin n)) := ⊤
local instance : MeasurableSingletonClass (SimpleGraph (Fin n)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩
local instance : MeasurableSpace (List (CompleteEdge n × Bool)) := ⊤
local instance : MeasurableSingletonClass (List (CompleteEdge n × Bool)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

def actualRepairSkeleton (keep cheap : CompleteEdge n → RepairTape n → Prop)
    [∀ e u, Decidable (keep e u)] [∀ e u, Decidable (cheap e u)] (u : RepairTape n) :=
  ((sortedOfferEdges u).filter fun e => decide (keep e u)).map
    (fun e => (e,decide (cheap e u)))

theorem actualRepairSkeleton_measurable (keep cheap : CompleteEdge n → RepairTape n → Prop)
    [∀ e u, Decidable (keep e u)] [∀ e u, Decidable (cheap e u)]
    (hk : ∀ e, MeasurableSet {u | keep e u}) (hc : ∀ e, MeasurableSet {u | cheap e u}) :
    Measurable (actualRepairSkeleton keep cheap) := by
  let F (L : List (CompleteEdge n)) (u : RepairTape n) :=
    (L.filter fun e => decide (keep e u)).map (fun e => (e,decide (cheap e u)))
  have hF (L) : Measurable (F L) := by
    induction L with
    | nil => exact measurable_const
    | cons e rest ih =>
      let E : Set (RepairTape n) := {u | keep e u}
      let C : Set (RepairTape n) := {u | cheap e u}
      let T (b : Bool) (u : RepairTape n) := (e,b) :: F rest u
      have H (b : Bool) : Measurable (T b) :=
        (measurable_of_countable (fun l : List (CompleteEdge n × Bool) => (e,b) :: l)).comp ih
      have hm : Measurable (C.piecewise (T true) (T false)) := Measurable.piecewise (hc e) (H true) (H false)
      have hh : Measurable (E.piecewise (C.piecewise (T true) (T false)) (F rest)) :=
        Measurable.piecewise (hk e) hm ih
      convert hh using 1
      funext u
      by_cases ha : keep e u <;> by_cases hb : cheap e u <;>
        simp [F,List.filter_cons,Set.piecewise,E,C,T,ha,hb]
  exact measurable_of_offer_chambers (fun q => F (List.ofFn (fun i => (edgeCod (CompleteEdge n)).symm (q i)))) (fun _ => hF _)

theorem actualRepairStageSpend_meas {t s p : ℝ}
    (A : RepairTape n → SimpleGraph (Fin n)) (hA : Measurable A) :
    Measurable (fun u => stageSpend (repairUnseenGraph s u) (A u) (repairStageOffers t s p u)) := by
  let keep (e : CompleteEdge n) (u : RepairTape n) := t < (u e).1 ∧ (u e).1 ≤ s
  let cheap (e : CompleteEdge n) (u : RepairTape n) := boundedRepairWeight (u e).2 ≤ p
  have hk (e : CompleteEdge n) : MeasurableSet {u | keep e u} := by
    have h : Measurable (fun u : RepairTape n => (u e).1) := measurable_fst.comp (measurable_pi_apply e)
    exact (measurableSet_lt (measurable_const (a:=t)) h).inter (measurableSet_le h (measurable_const (a:=s)))
  have hc (e : CompleteEdge n) : MeasurableSet {u | cheap e u} :=
    measurableSet_le (measurable_const.max (measurable_const.min
      (measurable_snd.comp (measurable_pi_apply e)))) measurable_const
  have H := stageSpend_measurable_from_skeleton _ A (repairUnseenGraph_measurable s) hA _
    (actualRepairSkeleton_measurable keep cheap hk hc)
  simpa only [actualRepairSkeleton,keep,cheap,repairStageOffers,furnishRepairCosts,
    repairPaidOffer,List.map_map,Function.comp_def] using H

theorem actualRepairEndSpend_meas {t : ℝ}
    (A : RepairTape n → SimpleGraph (Fin n)) (hA : Measurable A) :
    Measurable (fun u => stageSpend ⊥ (A u) (repairEndOffers t u)) := by
  let keep (e : CompleteEdge n) (u : RepairTape n) := t < (u e).1
  have hk (e : CompleteEdge n) : MeasurableSet {u | keep e u} :=
    measurableSet_lt measurable_const (measurable_fst.comp (measurable_pi_apply e))
  have hc (_ : CompleteEdge n) : MeasurableSet {u : RepairTape n | False} :=
    MeasurableSet.const _
  have H := stageSpend_measurable_from_skeleton (fun _ => ⊥) A measurable_const hA _
    (actualRepairSkeleton_measurable keep (fun _ _ => False) hk hc)
  simpa only [actualRepairSkeleton,keep,repairEndOffers,furnishRepairCosts,
    repairPaidOffer,List.map_map,Function.comp_def,decide_false] using H

theorem actualRepairSpend_integrable
    (A U : RepairTape n → SimpleGraph (Fin n)) (L : RepairTape n → List (PaidOffer (Fin n)))
    (hm : Measurable (fun u => stageSpend (U u) (A u) (L u)))
    (hL : ∀ u o, o ∈ L u → 0 ≤ o.cost ∧ o.cost ≤ 1) :
    Integrable (fun u => stageSpend (U u) (A u) (L u)) (genuineMarkedArrival (CompleteEdge n)) := by
  have hn (u) : 0 ≤ stageSpend (U u) (A u) (L u) := by
    generalize h : L u = l
    have H : ∀ o ∈ l, 0 ≤ o.cost := fun o ho => (hL u o (h.symm ▸ ho)).1
    clear h
    generalize A u = a
    induction l generalizing a with
    | nil => simp [stageSpend]
    | cons o l ih =>
      unfold stageSpend
      apply add_nonneg
      · split
        · exact H o (List.mem_cons_self)
        · exact le_rfl
      · exact ih (fun e he => H e (List.mem_cons_of_mem _ he)) _
  refine (integrable_const (n:ℝ)).mono hm.aestronglyMeasurable (ae_of_all _ fun u => ?_)
  change |stageSpend (U u) (A u) (L u)| ≤ |(n:ℝ)|
  rw [abs_of_nonneg (hn u),abs_of_nonneg (Nat.cast_nonneg _)]
  have H := stage_cost_by_component_drop (U u) (A u) (L u) 1 zero_le_one
    (fun o ho => Or.inl (hL u o ho).2)
  have hcard : components (A u) ≤ n := by
    have K := Nat.card_le_card_of_surjective (A u).connectedComponentMk Quot.mk_surjective
    simpa [components] using K
  have hh : ((components (A u)):ℝ) ≤ n := by exact_mod_cast hcard
  have hr : (0:ℝ) ≤ components (runStage (U u) (A u) ((L u).map PaidOffer.offer)) := Nat.cast_nonneg _
  linarith

#print axioms actualRepairSpend_integrable
