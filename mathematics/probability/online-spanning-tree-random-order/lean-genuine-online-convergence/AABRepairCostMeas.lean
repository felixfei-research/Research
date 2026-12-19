import AABRepairCausal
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

def furnishRepairCosts (u : OfferSample (CompleteEdge n))
    (L : List (CompleteEdge n × Bool)) : List (PaidOffer (Fin n)) :=
  L.map (fun (e,b) => ⟨completeEdgeOffer e b, boundedRepairWeight (u e).2⟩)

@[simp] theorem furnishRepairCosts_offers (u : OfferSample (CompleteEdge n))
    (L : List (CompleteEdge n × Bool)) :
    (furnishRepairCosts u L).map PaidOffer.offer = L.map (fun (e,b) => completeEdgeOffer e b) := by
  simp [furnishRepairCosts,List.map_map,Function.comp_def]

theorem stageSpend_fixed_skeleton_measurable (U A : OfferSample (CompleteEdge n) → SimpleGraph (Fin n))
    (hU : Measurable U) (hA : Measurable A) (L : List (CompleteEdge n × Bool)) :
    Measurable (fun u => stageSpend (U u) (A u) (furnishRepairCosts u L)) := by
  classical
  induction L generalizing A with
  | nil => exact measurable_const
  | cons eb L ih =>
    let o := completeEdgeOffer eb.1 eb.2
    let G := OfferGraph (L.map (fun (e,b) => completeEdgeOffer e b))
    let v (u) := U u ⊔ G
    let A' (u) := step (A u) (v u) o
    let B : Set (OfferSample (CompleteEdge n)) :=
      {u | ¬(A u).Reachable o.x o.y ∧ (o.cheap = true ∨ ¬(A u ⊔ v u).Connected)}
    have hv : Measurable v := (measurable_of_countable (fun H : SimpleGraph (Fin n) => H ⊔ G)).comp hU
    have hA' : Measurable A' :=
      (measurable_of_countable (fun p : SimpleGraph (Fin n) × SimpleGraph (Fin n) => step p.1 p.2 o)).comp
        (hA.prodMk hv)
    let C : Set (SimpleGraph (Fin n) × SimpleGraph (Fin n)) :=
      {p | ¬p.1.Reachable o.x o.y ∧ (o.cheap = true ∨ ¬(p.1 ⊔ p.2).Connected)}
    have hC : MeasurableSet C := by
      let c (p : SimpleGraph (Fin n) × SimpleGraph (Fin n)) := decide (p ∈ C)
      have he : C = c ⁻¹' {true} := by ext p; simp [c]
      rw [he]
      exact (measurable_of_countable c) (measurableSet_singleton true)
    have hB : MeasurableSet B := hC.preimage (hA.prodMk hv)
    have hw : Measurable (fun u : OfferSample (CompleteEdge n) => boundedRepairWeight (u eb.1).2) :=
      measurable_const.max (measurable_const.min (measurable_snd.comp (measurable_pi_apply _)))
    have hm : Measurable (B.piecewise (fun u => boundedRepairWeight (u eb.1).2) (fun _ => 0)) :=
      Measurable.piecewise hB hw measurable_const
    have hh := hm.add (ih A' hA')
    convert hh using 1
    funext u
    change stageSpend (U u) (A u)
      (⟨o,boundedRepairWeight (u eb.1).2⟩ :: furnishRepairCosts u L) =
        (if u ∈ B then _ else 0) + stageSpend (U u) (A' u) (furnishRepairCosts u L)
    rw [stageSpend,furnishRepairCosts_offers]
    simp [B, A', v, G]

theorem stageSpend_measurable_from_skeleton
    (U A : OfferSample (CompleteEdge n) → SimpleGraph (Fin n)) (hU : Measurable U) (hA : Measurable A)
    (L : OfferSample (CompleteEdge n) → List (CompleteEdge n × Bool)) (hL : Measurable L) :
    Measurable (fun u => stageSpend (U u) (A u) (furnishRepairCosts u (L u))) := by
  intro S hS
  have he : (fun u => stageSpend (U u) (A u) (furnishRepairCosts u (L u))) ⁻¹' S =
    ⋃ (l : List (CompleteEdge n × Bool)), (L ⁻¹' {l}) ∩
      (fun u => stageSpend (U u) (A u) (furnishRepairCosts u l)) ⁻¹' S := by
    ext u
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_singleton_iff]
    exact ⟨fun h => ⟨_,rfl,h⟩,fun ⟨l,hl,h⟩ => hl.symm ▸ h⟩
  rw [he]
  exact MeasurableSet.iUnion fun l =>
    (hL (measurableSet_singleton l)).inter (stageSpend_fixed_skeleton_measurable U A hU hA l hS)
