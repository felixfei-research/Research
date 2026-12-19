import AABRankReplay
open MeasureTheory ProbabilityTheory Set Function Finset Filter OnlineTreeControl SimpleGraph
open scoped ENNReal BigOperators
noncomputable section
namespace AABRank
open Classical AABFluid
set_option maxHeartbeats 1600000
attribute [local irreducible] actualVirtualReplay priorOffers
local instance (n : ℕ) : MeasurableSpace (Option (Fin n)) := ⊤
local instance (n : ℕ) : MeasurableSingletonClass (Option (Fin n)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

theorem freezeSchedule_measurable {n : ℕ} (D : Decision n) (hD : ∀ e, Measurable (D e))
    (s : Times (Nedge n)) : ∀ e, Measurable (freezeSchedule D s e) := by
  intro e
  have hs : Measurable (scheduleAt s) := measurable_of_countable _
  have hp : Measurable (reconstructPast s) := by
    apply measurable_pi_lambda
    intro i
    have he : Measurable (fun p : RankPast (CompleteEdge n) => p i) := measurable_pi_apply i
    have ht := hs.comp (measurable_fst.comp (measurable_snd.comp he))
    have hw := measurable_snd.comp (measurable_snd.comp he)
    exact (ht.prodMk hw).ite ((measurableSet_singleton true).preimage (measurable_fst.comp he))
      measurable_const
  exact (hD e).comp ((hs.comp measurable_fst).prodMk
    ((hp.comp (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd)))

theorem shadowBought_measurable {n : ℕ} (D : Decision n) (hD : ∀ e, Measurable (D e))
    (e : CompleteEdge n) : MeasurableSet {u | shadowBought D u e} := by
  let t (u : OfferSample (CompleteEdge n)) := (u e).1
  let w (u : OfferSample (CompleteEdge n)) := (u e).2
  let b (u : OfferSample (CompleteEdge n)) := actualVirtualReplay n n D (t u) u
  have ht : Measurable t := measurable_fst.comp (measurable_pi_apply e)
  have hw : Measurable w := measurable_snd.comp (measurable_pi_apply e)
  have hp := priorOffers_joint_measurable.comp (ht.prodMk measurable_id)
  have hb : Measurable b := (actualVirtualReplay_measurable n n D hD).comp (ht.prodMk measurable_id)
  have hd : Measurable (fun u => D e (t u,priorOffers (t u) u,b u,w u)) :=
    (hD e).comp (ht.prodMk (hp.prodMk (hb.prodMk hw)))
  have hneq : MeasurableSet {u | b u e.val.1 ≠ b u e.val.2} :=
    hb ((Set.toFinite {q : VirtualPartition n | q e.val.1 ≠ q e.val.2}).measurableSet)
  exact (measurableSet_le hw measurable_const).inter
    (((measurableSet_singleton true).preimage hd).inter hneq)

theorem shadowConnected_measurable {n : ℕ} (D : Decision n) (hD : ∀ e, Measurable (D e)) :
    MeasurableSet {u | (selectedGraph n (shadowPurchasedList D u)).Connected} := by
  let F (p : Equiv.Perm (Fin (Nedge n))) (u : OfferSample (CompleteEdge n)) : Bool :=
    decide ((selectedGraph n ((List.ofFn (fun i => (edgeCod (CompleteEdge n)).symm (p i))).filter
      (fun e => decide (shadowBought D u e)))).Connected)
  have hm (p) : Measurable (F p) := by
    let A (u : OfferSample (CompleteEdge n)) (e : CompleteEdge n) := decide (shadowBought D u e)
    let Z (a : CompleteEdge n → Bool) : Bool :=
      decide ((selectedGraph n ((List.ofFn (fun i => (edgeCod (CompleteEdge n)).symm (p i))).filter a)).Connected)
    have hA : Measurable A := measurable_pi_lambda _ fun e =>
      measurable_const.ite (shadowBought_measurable D hD e) measurable_const
    exact (measurable_of_finite Z).comp hA
  have hs := measurable_of_offer_chambers F hm
  have he : {u | (selectedGraph n (shadowPurchasedList D u)).Connected} =
      (fun u => F (offerPermutation u) u) ⁻¹' {true} := by
    ext u
    simp [F,shadowPurchasedList,sortedOfferEdges]
  rw [he]
  exact (measurableSet_singleton true).preimage hs
end AABRank
