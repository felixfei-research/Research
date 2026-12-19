import AABRepairCausal
import AABRepairFrozenTower
open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators Interval Topology
noncomputable section
namespace AABFluid
open Classical
variable {n : ℕ}
set_option maxHeartbeats 1800000
local instance : MeasurableSpace (SimpleGraph (Fin n)) := ⊤
local instance : MeasurableSingletonClass (SimpleGraph (Fin n)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩
local instance : MeasurableSpace (List (Offer (Fin n))) := ⊤

abbrev RepairTape (n : ℕ) := OfferSample (CompleteEdge n)

theorem calculatedRepairA_meas {η q : ℝ} (B : RepairTape n → SimpleGraph (Fin n))
    (hB : Measurable B) (j : ℕ) :
    Measurable (fun u => calculatedRepairA η q (B u) u j) := by
  induction j with
  | zero => exact hB
  | succ j ih => exact (actualStageGraph_joint_measurable _ _ _).comp (ih.prodMk measurable_id)

def emptyFrozenStage [Nonempty (Fin n)] (δ q : ℝ) (A : SimpleGraph (Fin n))
    (L : Measure (RepairTape n)) [IsProbabilityMeasure L] :
    FrozenStage n δ q A ⊥ (RepairTape n) := by
  refine {
    law := L
    isProbability := inferInstance
    later := fun _ => ⊥
    offers := fun _ => []
    r := fun _ => components A - 1
    r_meas := measurable_const
    labels := ?_
    marks := fun _ => ∅
    marks_meas := fun _ => MeasurableSet.empty
    probability := ?_
    indep := ?_
    markedOffer := ?_ }
  · intro x
    have h : 1 ≤ components A := components_positive A
    change A.ConnectedComponent ≃ Fin (components A - 1 + 1)
    apply Fintype.equivFinOfCardEq
    rw [Nat.sub_add_cancel h,components,Nat.card_eq_fintype_card]
  · intro e h
    exact False.elim h
  · intro b
    have hh : unseenCut (⊥ : SimpleGraph (Fin n)) b = ∅ := by
      ext a
      simp [unseenCut]
    rw [hh]
    apply (iIndepSet_iff_meas_biInter (fun _ => MeasurableSet.empty.compl)).2
    intro s
    have hs : s = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x _
      exact Finset.notMem_empty _ x.prop
    simp [hs]
  · intro x e h
    exact False.elim h

theorem residual_integrable_actual [Nonempty (Fin n)] (G : RepairTape n → SimpleGraph (Fin n))
    (hG : Measurable G) :
    Integrable (fun u => residual (G u)) (genuineMarkedArrival (CompleteEdge n)) := by
  have hm := (measurable_of_countable (residual (n:=n))).comp hG
  refine (integrable_const (n:ℝ)).mono hm.aestronglyMeasurable (ae_of_all _ fun u => ?_)
  change |residual (G u)| ≤ |(n:ℝ)|
  rw [abs_of_nonneg (residual_nonneg _),abs_of_nonneg (Nat.cast_nonneg _)]
  exact residual_size _

def actualRepairStageSchedule (η : ℝ) (J : ℕ) (j : ℕ) (u : RepairTape n) :
    SimpleGraph (Fin n) := if j ≤ J then repairUnseenGraph (repairStageTime η j) u else ⊥

theorem actualRepairStageSchedule_meas (η : ℝ) (J j : ℕ) :
    Measurable (actualRepairStageSchedule (n:=n) η J j) := by
  unfold actualRepairStageSchedule
  by_cases hj : j ≤ J
  · simpa only [if_pos hj] using repairUnseenGraph_measurable (n:=n) (repairStageTime η j)
  · simp only [if_neg hj]; exact measurable_const

theorem actualRepair_anyBad_meas (η : ℝ) (J : ℕ) :
    MeasurableSet (anyBad η J (actualRepairStageSchedule (n:=n) η J)) := by
  unfold anyBad
  apply MeasurableSet.iUnion
  intro j
  apply MeasurableSet.iUnion
  intro _
  exact (show MeasurableSet {G : SimpleGraph (Fin n) | ¬ goodStart (decayWidth η j) G}
    from MeasurableSpace.measurableSet_top).preimage (actualRepairStageSchedule_meas η J j)

def actualRepairOrders (n : ℕ) (η q : ℝ) (j : ℕ) (u : RepairTape n) : List (PaidOffer (Fin n)) :=
  repairStageOffers (repairStageTime η j) (repairStageTime η (j+1)) (stagePrice n η q j) u

def frozenStageChangeUnseen {δ q : ℝ} {A U V : SimpleGraph (Fin n)} (h : U=V)
    (F : FrozenStage n δ q A U (RepairTape n)) : FrozenStage n δ q A V (RepairTape n) :=
  h ▸ F

@[simp] theorem frozenStageChangeUnseen_r {δ q : ℝ} {A U V : SimpleGraph (Fin n)} (h : U=V)
    (F : FrozenStage n δ q A U (RepairTape n)) :
    (frozenStageChangeUnseen h F).r = F.r := by subst V; rfl

@[simp] theorem frozenStageChangeUnseen_law {δ q : ℝ} {A U V : SimpleGraph (Fin n)} (h : U=V)
    (F : FrozenStage n δ q A U (RepairTape n)) :
    (frozenStageChangeUnseen h F).law = F.law := by subst V; rfl

def actualGenuineRepair {J : ℕ} {η q : ℝ} (hn : 0 < n) (hη : 0 < η) (hη1 : η ≤ 1)
    (hq : 0 < q) (hq1 : q < 1/8) (hp : ∀ j ≤ J, stagePrice n η q j ≤ 1)
    (B : RepairTape n → SimpleGraph (Fin n)) (hB : Measurable B)
    (hBpast : ∀ j u, B (currentOffers (repairStageTime η j) u) = B u)
    (hstart : ∀ u, (B u ⊔ repairUnseenGraph (repairStageTime η 0) u).Connected)
    (hcost : ∀ j < J, Integrable (fun u =>
      stageSpend (repairUnseenGraph (repairStageTime η (j+1)) u) (calculatedRepairA η q (B u) u j)
        (actualRepairOrders n η q j u)) (genuineMarkedArrival (CompleteEdge n)))
    (hend : Integrable (fun u =>
      stageSpend ⊥ (calculatedRepairA η q (B u) u J) (repairEndOffers (repairStageTime η J) u))
        (genuineMarkedArrival (CompleteEdge n))) :
    GenuineRepair (genuineMarkedArrival (CompleteEdge n)) n J η q := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let A (j : ℕ) (u : RepairTape n) := calculatedRepairA η q (B u) u j
  let U := actualRepairStageSchedule (n:=n) η J
  let W := actualRepairOrders n η q
  let Z := repairEndOffers (n:=n) (repairStageTime η J)
  have h0 (j) : 0 ≤ repairStageTime η j := by
    have hm := repairStageTime_mono hη.le (Nat.zero_le j)
    have hh : 0 ≤ repairStageTime η 0 := by simpa [repairStageTime,decayWidth] using sub_nonneg.mpr hη1
    exact hh.trans hm
  have h1 := repairStageTime_lt_one hη
  have hm (j) : repairStageTime η j ≤ repairStageTime η (j+1) :=
    repairStageTime_mono hη.le (Nat.le_succ _)
  have hprice (j) : 0 ≤ stagePrice n η q j := by
    have hb := choosePrice_pos hq (by linarith : q < 1)
    have hd : 0 < decayWidth η j := by unfold decayWidth; positivity
    unfold stagePrice
    positivity
  have hu (j) (hj : j ≤ J) (u : RepairTape n) : U j u = repairUnseenGraph (repairStageTime η j) u := if_pos hj
  let f (j : ℕ) (u : RepairTape n) : FrozenStage n (decayWidth η j) q (A j u) (U j u) (RepairTape n) := by
    by_cases hj : j ≤ J
    · exact frozenStageChangeUnseen (hu j hj u).symm
        (actualFrozenStage (h0 j) (h1 j) (hm j) (h1 (j+1)).le (hprice j)
          (hp j hj) (repairStageMarkMass hη q j) (A j u) u)
    · have H : U j u = ⊥ := if_neg hj
      rw [H]
      exact emptyFrozenStage _ _ _ (genuineMarkedArrival (CompleteEdge n))
  refine {
    A := A
    U := U
    order := W
    endOrder := Z
    physical := ?_
    startProtected := ?_
    allRemaining := ?_
    endRemaining := ?_
    priceRange := fun j _ u => (repairStageOffers_legal _ _ _ u).1
    priceCheap := fun j _ u => (repairStageOffers_legal _ _ _ u).2
    endOnly := fun u => (repairEndOffers_legal _ u).2
    endPrice := fun u => (repairEndOffers_legal _ u).1
    model := f
    tower := ?_
    residualIntegrable := fun j _ => residual_integrable_actual _ (calculatedRepairA_meas B hB j)
    spendIntegrable := ?_
    endIntegrable := hend
    markChernoff := ?_
    bad_meas := actualRepair_anyBad_meas η J }
  · intro j hj u
    rw [hu (j+1) (by omega)]
    rfl
  · intro u
    rw [hu 0 (Nat.zero_le _)]
    exact hstart u
  · intro j hj u
    rw [hu j (by omega),hu (j+1) (by omega)]
    exact repairUnseenGraph_decompose _ _ _ (hm j) u
  · intro u
    rw [hu J le_rfl]
    rfl
  · intro j hj
    have hh : ∀ u, A j (currentOffers (repairStageTime η j) u) = A j u := fun u =>
      actualCalculatedRepair_current hη.le B u j le_rfl (h1 j).le (hBpast j u)
    have H := actualFrozen_residual_tower (h0 j) (h1 j) (hm j) (h1 (j+1)).le (hprice j)
      (hp j (by omega)) (repairStageMarkMass hη q j) (A j) (calculatedRepairA_meas B hB j)
    simp_rw [hh] at H
    change (∫ u, residual (actualStageGraph _ _ _ (A j u) u) ∂_) = _
    rw [H]
    congr 1
    funext u
    dsimp only [f]
    rw [dif_pos (show j ≤ J by omega)]
    simp only [frozenStageChangeUnseen_r,frozenStageChangeUnseen_law]
    rw [hh u]
  · intro j hj
    simp_rw [hu (j+1) (show j+1 ≤ J by omega)]
    exact hcost j hj
  · intro j hj S _ _
    simp_rw [hu j hj]
    have H := repairUnseenGraph_markChernoff (h0 j) (h1 j).le S
    simpa [repairStageTime] using H

#print axioms actualGenuineRepair
