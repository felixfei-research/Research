import AABRepairFrozenMarks
open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators Interval Topology
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1500000
variable {n : ℕ}

local instance : MeasurableSpace (SimpleGraph (Fin n)) := ⊤
local instance : MeasurableSingletonClass (SimpleGraph (Fin n)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩
local instance : MeasurableSpace (List (Offer (Fin n))) := ⊤
local instance : MeasurableSingletonClass (List (Offer (Fin n))) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩
local instance : Finite (Offer (Fin n)) := Finite.of_injective
    (fun o => (o.x,o.y,o.cheap)) (by
      rintro ⟨x,y,h,c⟩ ⟨x',y',h',c'⟩ H
      cases H
      rfl)

theorem repairStageOfferList_measurable (t s p : ℝ) :
    Measurable (fun u : OfferSample (CompleteEdge n) =>
      (repairStageOffers t s p u).map PaidOffer.offer) := by
  let F (L : List (CompleteEdge n)) (u : OfferSample (CompleteEdge n)) :=
    ((L.filter fun e => decide (t<(u e).1 ∧ (u e).1≤s)).map
      (repairPaidOffer u (fun e => decide (boundedRepairWeight (u e).2 ≤ p)))).map PaidOffer.offer
  have hF (L) : Measurable (F L) := by
    induction L with
    | nil => exact measurable_const
    | cons e rest ih =>
      have ht : Measurable (fun u : OfferSample (CompleteEdge n) => (u e).1) :=
        measurable_fst.comp (measurable_pi_apply e)
      have hp : Measurable (fun u : OfferSample (CompleteEdge n) => boundedRepairWeight (u e).2) :=
        measurable_const.max (measurable_const.min (measurable_snd.comp (measurable_pi_apply e)))
      have he := (measurableSet_lt (measurable_const (a:=t)) ht).inter (measurableSet_le ht (measurable_const (a:=s)))
      have hc := measurableSet_le hp (measurable_const (a:=p))
      have H (b : Bool) : Measurable (fun u => completeEdgeOffer e b :: F rest u) :=
        (measurable_of_countable (fun l : List (Offer (Fin n)) => completeEdgeOffer e b :: l)).comp ih
      classical
      let E : Set (OfferSample (CompleteEdge n)) := {u | t < (u e).1} ∩ {u | (u e).1 ≤ s}
      let C : Set (OfferSample (CompleteEdge n)) := {u | boundedRepairWeight (u e).2 ≤ p}
      let T (b : Bool) (u : OfferSample (CompleteEdge n)) := completeEdgeOffer e b :: F rest u
      have hm : Measurable (C.piecewise (T true) (T false)) := Measurable.piecewise hc (H true) (H false)
      have hh : Measurable (E.piecewise (C.piecewise (T true) (T false)) (F rest)) :=
        Measurable.piecewise he hm ih
      convert hh using 1
      funext u
      by_cases ha : t < (u e).1 ∧ (u e).1 ≤ s <;>
        by_cases hb : boundedRepairWeight (u e).2 ≤ p <;>
        simp [F, List.filter_cons, repairPaidOffer, Set.piecewise, E, C, T, ha, hb]
  intro A hA
  let S (q : Equiv.Perm (Fin (Fintype.card (CompleteEdge n)))) : Set (OfferSample (CompleteEdge n)) :=
    {u | offerPermutation u = q} ∩ (F (List.ofFn (fun i => (edgeCod (CompleteEdge n)).symm (q i)))) ⁻¹' A
  have he : (fun u : OfferSample (CompleteEdge n) => (repairStageOffers t s p u).map PaidOffer.offer) ⁻¹' A =
      ⋃ q, S q := by
    ext u
    simp only [S,Set.mem_preimage,mem_iUnion,mem_inter_iff,mem_setOf_eq]
    constructor
    · intro h; exact ⟨_,rfl,h⟩
    · rintro ⟨q,hq,hm⟩
      simpa [repairStageOffers,sortedOfferEdges,hq,F] using hm
  rw [he]
  exact MeasurableSet.iUnion fun q => (offerOrder_chamber_measurable q).inter (hF _ hA)

#print axioms repairStageOfferList_measurable

theorem repairUnseenGraph_measurable (t : ℝ) :
    Measurable (repairUnseenGraph (n:=n) t) := by
  classical
  apply measurable_to_countable'
  intro H
  let Q (a : Fin n × Fin n) : Set (OfferSample (CompleteEdge n)) :=
    {u | (repairUnseenGraph t u).Adj a.1 a.2}
  have hm (a : Fin n × Fin n) : MeasurableSet (Q a) := by
    by_cases hne : a.1 ≠ a.2
    · have he : Q a = {u | t < (u (canonicalCompleteEdge a.1 a.2 hne)).1} := by
        ext u
        exact repairUnseenGraph_edges t u _ _ hne
      rw [he]
      exact measurableSet_lt measurable_const (measurable_fst.comp (measurable_pi_apply _))
    · have he : Q a = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        exact fun _ h => hne (SimpleGraph.ne_of_adj _ h)
      rw [he]
      exact MeasurableSet.empty
  have he : repairUnseenGraph (n:=n) t ⁻¹' {H} =
      ⋂ a : Fin n × Fin n, if H.Adj a.1 a.2 then Q a else (Q a)ᶜ := by
    ext u
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter]
    constructor
    · intro hu a
      by_cases h : H.Adj a.1 a.2
      · simp only [if_pos h,Q,Set.mem_setOf_eq]
        exact hu.symm ▸ h
      · simp only [if_neg h,Q,Set.mem_compl_iff,Set.mem_setOf_eq]
        exact hu.symm ▸ h
    · intro hu
      apply SimpleGraph.ext
      funext x y
      apply propext
      specialize hu (x,y)
      by_cases ha : H.Adj x y
      · simp [ha,Q] at hu
        exact iff_of_true hu ha
      · simp [ha,Q] at hu
        exact iff_of_false hu ha
  rw [he]
  apply MeasurableSet.iInter
  intro a
  split
  · exact hm a
  · exact (hm a).compl

def actualStageGraph (t s p : ℝ) (A : SimpleGraph (Fin n))
    (u : OfferSample (CompleteEdge n)) : SimpleGraph (Fin n) :=
  runStage (repairUnseenGraph s u) A ((repairStageOffers t s p u).map PaidOffer.offer)

theorem actualStageGraph_joint_measurable (t s p : ℝ) :
    Measurable (fun w : SimpleGraph (Fin n) × OfferSample (CompleteEdge n) =>
      actualStageGraph t s p w.1 w.2) := by
  let f (v : SimpleGraph (Fin n) × SimpleGraph (Fin n) × List (Offer (Fin n))) :=
    runStage v.1 v.2.1 v.2.2
  have hf : Measurable f := measurable_of_countable f
  exact hf.comp (((repairUnseenGraph_measurable s).comp measurable_snd).prodMk
    (measurable_fst.prodMk ((repairStageOfferList_measurable t s p).comp measurable_snd)))

def actualFrozenAvailableMarks (t s p : ℝ) (u : OfferSample (CompleteEdge n))
    (e : Fin n × Fin n) : Set (OfferSample (CompleteEdge n)) :=
  if (repairUnseenGraph t u).Adj e.1 e.2 then actualFrozenMarks t s p e else ∅

def actualFrozenStage [Nonempty (Fin n)] {t s p q δ : ℝ}
    (ht : 0 ≤ t) (ht1 : t < 1) (hts : t ≤ s) (hs : s ≤ 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hmass : (s-t)*p/(1-t) = choosePrice q/(2*n*δ))
    (A : SimpleGraph (Fin n)) (u : OfferSample (CompleteEdge n)) :
    FrozenStage n δ q A (repairUnseenGraph t u) (OfferSample (CompleteEdge n)) := by
  let L := independentTapeSuffixLaw t (CompleteEdge n)
  haveI : IsProbabilityMeasure (suffixOfferLaw t) := suffixOfferLaw_probability t ht ht1
  let fill (y : OfferSample (CompleteEdge n)) := refillUnseenTape t (u,y)
  let H y := actualStageGraph t s p A (fill y)
  let r y := components (H y)-1
  have hf : Measurable fill := (refillUnseenTape_measurable t).comp (measurable_const.prodMk measurable_id)
  have hh : Measurable H := (actualStageGraph_joint_measurable t s p).comp (measurable_const.prodMk hf)
  refine { law := L
           isProbability := inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : CompleteEdge n => suffixOfferLaw t))
           later := fun y => repairUnseenGraph s (fill y)
           offers := fun y => (repairStageOffers t s p (fill y)).map PaidOffer.offer
           r := r
           r_meas := (measurable_of_countable (fun G : SimpleGraph (Fin n) => components G - 1)).comp hh
           labels := ?_
           marks := actualFrozenAvailableMarks t s p u
           marks_meas := ?_
           probability := ?_
           indep := ?_
           markedOffer := ?_ }
  · intro y
    have hc : 1 ≤ components (H y) := components_positive _
    apply Fintype.equivFinOfCardEq
    change Fintype.card (H y).ConnectedComponent = components (H y) - 1 + 1
    rw [Nat.sub_add_cancel hc,components,Nat.card_eq_fintype_card]
  · intro e
    unfold actualFrozenAvailableMarks
    split
    · exact actualFrozenMarks_meas _ _ _ _
    · exact MeasurableSet.empty
  · intro e he
    rw [actualFrozenAvailableMarks, if_pos he]
    exact (actualFrozenMarks_real ht hts hs ht1 hp hp1 u e he).trans hmass
  · intro b
    have H := actualFrozenMarks_indep (s:=s) (p:=p) ht ht1 (repairUnseenGraph t u) b
    convert H using 1
    funext e
    have he := (Finset.mem_filter.mp e.prop).2
    rw [actualFrozenAvailableMarks,if_pos he]
  · intro y e hy
    by_cases he : (repairUnseenGraph t u).Adj e.1 e.2
    · simp only [actualFrozenAvailableMarks,if_pos he] at hy
      exact actualFrozenMarks_in_offers hp u y e he hy
    · simp [actualFrozenAvailableMarks,he] at hy

#print axioms actualFrozenStage
