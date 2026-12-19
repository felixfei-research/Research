import AABRepairActualBound
open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators Interval Topology
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1700000
variable {n : ℕ}
local instance : MeasurableSpace (SimpleGraph (Fin n)) := ⊤
local instance : MeasurableSingletonClass (SimpleGraph (Fin n)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩
local instance : MeasurableSpace (List (CompleteEdge n × Bool)) := ⊤
local instance : MeasurableSpace (List (Offer (Fin n))) := ⊤
local instance : MeasurableSingletonClass (List (CompleteEdge n × Bool)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩
local instance : MeasurableSingletonClass (List (Offer (Fin n))) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

local instance : Finite (Offer (Fin n)) := Finite.of_injective
    (fun o => (o.x,o.y,o.cheap)) (by
      rintro ⟨x,y,h,c⟩ ⟨x',y',h',c'⟩ H
      cases H
      rfl)
attribute [local irreducible] actualVirtualReplay priorOffers
local instance : MeasurableSpace (Option (Fin n)) := ⊤
local instance : MeasurableSingletonClass (Option (Fin n)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

theorem repairEarlyOffers_current (buy : RepairTape n → CompleteEdge n → Bool)
    (u : RepairTape n) {h t : ℝ} (hht : h ≤ t) (ht : t ≤ 1)
    (hbuy : ∀ e, (u e).1 ≤ h → buy (currentOffers t u) e = buy u e) :
    repairEarlyOffers h (currentOffers t u) (buy (currentOffers t u)) =
      repairEarlyOffers h u (buy u) := by
  change (inclusiveEdgePrefix h (currentOffers t u)).map _ = (inclusiveEdgePrefix h u).map _
  rw [inclusiveEdgePrefix_current u hht ht]
  apply List.map_congr_left
  intro e he
  have hh : (u e).1 ≤ h := of_decide_eq_true (List.mem_filter.mp he).2
  have heq : currentOffers t u e = u e := by simp [currentOffers,hh.trans hht]
  simp [repairPaidOffer,heq,hbuy e hh]

theorem actualEarlyProtectedGraph_current (buy : RepairTape n → CompleteEdge n → Bool)
    (u : RepairTape n) {h t : ℝ} (hht : h ≤ t) (ht : t ≤ 1)
    (hbuy : ∀ e, (u e).1 ≤ h → buy (currentOffers t u) e = buy u e) :
    actualEarlyProtectedGraph h (currentOffers t u) (buy (currentOffers t u)) =
      actualEarlyProtectedGraph h u (buy u) := by
  unfold actualEarlyProtectedGraph
  rw [repairUnseenGraph_current u hht ht,repairEarlyOffers_current buy u hht ht hbuy]

theorem actualEarlyOfferList_meas {h : ℝ} (buy : RepairTape n → CompleteEdge n → Bool)
    (hbuy : ∀ e, Measurable (fun u => buy u e)) :
    Measurable (fun u => (repairEarlyOffers h u (buy u)).map PaidOffer.offer) := by
  let keep (e : CompleteEdge n) (u : RepairTape n) := (u e).1 ≤ h
  let cheap (e : CompleteEdge n) (u : RepairTape n) := buy u e = true
  have hk (e) : MeasurableSet {u | keep e u} :=
    measurableSet_le (measurable_fst.comp (measurable_pi_apply e)) measurable_const
  have hc (e) : MeasurableSet {u | cheap e u} := (hbuy e) (measurableSet_singleton true)
  have hg := (measurable_of_countable (fun L : List (CompleteEdge n × Bool) =>
      L.map (fun (e,b) => completeEdgeOffer e b))).comp (actualRepairSkeleton_measurable keep cheap hk hc)
  simpa [actualRepairSkeleton,keep,cheap,repairEarlyOffers,repairPaidOffer,List.map_map,Function.comp_def,
    decide_eq_true_eq] using hg

theorem actualEarlyProtectedGraph_meas {h : ℝ} (buy : RepairTape n → CompleteEdge n → Bool)
    (hbuy : ∀ e, Measurable (fun u => buy u e)) :
    Measurable (fun u => actualEarlyProtectedGraph h u (buy u)) := by
  let f (x : SimpleGraph (Fin n) × List (Offer (Fin n))) := runStage x.1 ⊥ x.2
  exact (measurable_of_countable f).comp ((repairUnseenGraph_measurable h).prodMk
    (actualEarlyOfferList_meas buy hbuy))

#print axioms actualEarlyProtectedGraph_current
#print axioms actualEarlyProtectedGraph_meas

def realEarlyBuy (K : ℕ) (M : ℝ) (D : Decision n) (u : RepairTape n) (e : CompleteEdge n) : Bool :=
  let t := (u e).1
  let b := actualVirtualReplay K M D t u
  decide ((u e).2 ≤ M/n ∧ D e (t,priorOffers t u,b,(u e).2) = true ∧ b e.val.1 ≠ b e.val.2)

theorem realEarlyBuy_meas (K : ℕ) (M : ℝ) (D : Decision n) (hD : ∀ e, Measurable (D e)) (e) :
    Measurable (fun u => realEarlyBuy K M D u e) := by
  classical
  let t (u : RepairTape n) := (u e).1
  let w (u : RepairTape n) := (u e).2
  let b (u : RepairTape n) := actualVirtualReplay K M D (t u) u
  have ht : Measurable t := measurable_fst.comp (measurable_pi_apply e)
  have hw : Measurable w := measurable_snd.comp (measurable_pi_apply e)
  have hb : Measurable b := (actualVirtualReplay_measurable K M D hD).comp (ht.prodMk measurable_id)
  have hp := priorOffers_joint_measurable.comp (ht.prodMk measurable_id)
  have hd : Measurable (fun u : RepairTape n => D e (t u,priorOffers (t u) u,b u,w u)) :=
    (hD e).comp (ht.prodMk (hp.prodMk (hb.prodMk hw)))
  let S : Set (RepairTape n) := {u | w u ≤ M/n ∧ D e (t u,priorOffers (t u) u,b u,w u) = true ∧
    b u e.val.1 ≠ b u e.val.2}
  have hm : MeasurableSet S := (measurableSet_le hw measurable_const).inter
    (((measurableSet_singleton true).preimage hd).inter
      (hb ((Set.toFinite {x : VirtualPartition n | x e.val.1 ≠ x e.val.2}).measurableSet)))
  have hf : Measurable (S.piecewise (fun _ => true) (fun _ => false)) :=
    measurable_const.piecewise hm measurable_const
  convert hf using 1

theorem realEarlyBuy_current (K : ℕ) (M : ℝ) (D : Decision n) (u : RepairTape n)
    (e : CompleteEdge n) {t : ℝ} (ht : t ≤ 1) (he : (u e).1 ≤ t) :
    realEarlyBuy K M D (currentOffers t u) e = realEarlyBuy K M D u e := by
  have heu : currentOffers t u e = u e := by simp [currentOffers,he]
  have hp : priorOffers (u e).1 (currentOffers t u) = priorOffers (u e).1 u := by
    funext i
    by_cases hs : (u i).1 ≤ t
    · simp [priorOffers,currentOffers,hs]
    · have he1 : ¬ (u i).1 < (u e).1 := fun h => hs (h.le.trans he)
      have he2 : ¬ (2:ℝ) < (u e).1 := by linarith
      simp [priorOffers,currentOffers,hs,he1,he2]
  have hb : actualVirtualReplay K M D (u e).1 (currentOffers t u) =
      actualVirtualReplay K M D (u e).1 u := by
    rw [← actualVirtualReplay_causal K M D _ (he.trans ht) (currentOffers t u),hp,
      actualVirtualReplay_causal K M D _ (he.trans ht) u]
  unfold realEarlyBuy
  simp only [heu,hp,hb]

#print axioms realEarlyBuy_meas
#print axioms realEarlyBuy_current
