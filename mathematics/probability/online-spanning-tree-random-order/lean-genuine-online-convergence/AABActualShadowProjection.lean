import AABShadowDeletion

open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators Interval Topology
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1700000
variable {n : ℕ}

local instance : MeasurableSpace (Option (Fin n)) := ⊤
local instance : MeasurableSingletonClass (Option (Fin n)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

def projectSpanningDecision (D : Decision n) : Decision n := fun e z =>
  let b := actualVirtualReplay n n D z.1 z.2.1
  decide (D e (z.1,z.2.1,b,z.2.2.2) = true ∧ b e.val.1 ≠ b e.val.2)

def shadowBought (D : Decision n) (u : OfferSample (CompleteEdge n)) (e : CompleteEdge n) : Prop :=
  let t := (u e).1
  let b := actualVirtualReplay n n D t u
  (u e).2 ≤ (n:ℝ)/n ∧ D e (t,priorOffers t u,b,(u e).2) = true ∧ b e.val.1 ≠ b e.val.2

def shadowPurchasedList (D : Decision n) (u : OfferSample (CompleteEdge n)) :
    List (CompleteEdge n) := (sortedOfferEdges u).filter (fun e => decide (shadowBought D u e))

def shadowKept (h M : ℝ) (u : OfferSample (CompleteEdge n)) (e : CompleteEdge n) : Bool :=
  decide ((u e).1 ≤ h ∧ (u e).2 ≤ M/n)

attribute [local irreducible] actualVirtualReplay priorOffers

theorem projectSpanningDecision_measurable (D : Decision n) (hD : ∀ e, Measurable (D e))
    (e : CompleteEdge n) : Measurable (projectSpanningDecision D e) := by
  classical
  let Z := ℝ × (OfferSample (CompleteEdge n) × (VirtualPartition n × ℝ))
  let b (z : Z) := actualVirtualReplay n n D z.1 z.2.1
  have ht : Measurable (fun z : Z => z.1) := measurable_fst
  have hu : Measurable (fun z : Z => z.2.1) := measurable_fst.comp measurable_snd
  have hw : Measurable (fun z : Z => z.2.2.2) := measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hb : Measurable b := (actualVirtualReplay_measurable n n D hD).comp (ht.prodMk hu)
  have hd : Measurable (fun z : Z => D e (z.1,z.2.1,b z,z.2.2.2)) :=
    (hD e).comp (ht.prodMk (hu.prodMk (hb.prodMk hw)))
  let S : Set Z := {z | D e (z.1,z.2.1,b z,z.2.2.2) = true ∧ b z e.val.1 ≠ b z e.val.2}
  have hS : MeasurableSet S :=
    ((measurableSet_singleton true).preimage hd).inter
      (hb ((Set.toFinite {q : VirtualPartition n | q e.val.1 ≠ q e.val.2}).measurableSet))
  have hM : Measurable (S.piecewise (fun _ => true) (fun _ => false)) :=
    measurable_const.piecewise hS measurable_const
  have hEq : projectSpanningDecision D e = S.piecewise (fun _ => true) (fun _ => false) := by
    funext z
    unfold projectSpanningDecision Set.piecewise
    change decide (z ∈ S) = _
    by_cases h : z ∈ S <;> simp [h]
  rwa [hEq]

theorem projectSpanningDecision_on_offer (D : Decision n) (u : OfferSample (CompleteEdge n))
    (e : CompleteEdge n) (b : VirtualPartition n) (he : (u e).1 ≤ 1) :
    projectSpanningDecision D e ((u e).1,priorOffers (u e).1 u,b,(u e).2) = true ↔
    D e ((u e).1,priorOffers (u e).1 u,actualVirtualReplay n n D (u e).1 u,(u e).2) = true ∧
      actualVirtualReplay n n D (u e).1 u e.val.1 ≠ actualVirtualReplay n n D (u e).1 u e.val.2 := by
  unfold projectSpanningDecision
  simp only [actualVirtualReplay_causal n n D (u e).1 he u,decide_eq_true_eq]

theorem projected_auxiliary_is_kept_shadow (K : ℕ) {M h : ℝ} (hMn : M ≤ n)
    (D : Decision n) (u : OfferSample (CompleteEdge n)) (ht : ∀ e, (u e).1 ≤ 1) :
    inclusiveVirtualReplay K M (projectSpanningDecision D) h u =
      ((shadowPurchasedList D u).filter (shadowKept h M u)).foldl (followSelectedVirtual K) (initialPartition n) := by
  have htrans (L : List (CompleteEdge n)) (b : VirtualPartition n) :
      ((L.filter fun e => (u e).1 ≤ h).foldl
        (virtualAdvance K M (projectSpanningDecision D) u) b) =
      ((L.filter fun e => decide (shadowBought D u e)).filter (shadowKept h M u)).foldl
        (followSelectedVirtual K) b := by
    induction L generalizing b with
    | nil => rfl
    | cons e L ih =>
      have hbought : shadowBought D u e ↔
          (u e).2 ≤ (n:ℝ)/n ∧
           projectSpanningDecision D e ((u e).1,priorOffers (u e).1 u,b,(u e).2) = true := by
        simp only [shadowBought,projectSpanningDecision_on_offer D u e b (ht e)]
      have hcost : (u e).2 ≤ M/n → (u e).2 ≤ (n:ℝ)/n := fun hle =>
        hle.trans (div_le_div_of_nonneg_right hMn (Nat.cast_nonneg n))
      let accept : Prop := (u e).2 ≤ M/n ∧
        projectSpanningDecision D e ((u e).1,priorOffers (u e).1 u,b,(u e).2) = true
      have hbool : (shadowKept h M u e && decide (shadowBought D u e)) =
          decide ((u e).1 ≤ h ∧ accept) := by
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true,shadowKept,decide_eq_true_eq,hbought,accept]
        constructor
        · rintro ⟨⟨h1,h2⟩,_,h3⟩
          exact ⟨h1,h2,h3⟩
        · rintro ⟨h1,h2,h3⟩
          exact ⟨⟨h1,h2⟩,hcost h2,h3⟩
      rw [List.filter_filter]
      simp only [List.filter_cons,hbool]
      by_cases het : (u e).1 ≤ h
      · rw [if_pos (decide_eq_true_eq.mpr het)]
        rw [List.foldl_cons]
        have hval : virtualAdvance K M (projectSpanningDecision D) u b e =
            if accept then followSelectedVirtual K b e else b := rfl
        rw [hval]
        by_cases hA : accept
        · simp only [het,hA,true_and,decide_true,if_true,List.foldl_cons]
          simpa only [List.filter_filter] using ih (followSelectedVirtual K b e)
        · simp only [hA,and_false,decide_false,if_false,Bool.false_eq_true]
          simpa only [List.filter_filter] using ih b
      · simp only [het, false_and, decide_false, if_false, Bool.false_eq_true]
        simpa only [List.filter_filter] using ih b

  exact htrans _ _

theorem projected_actual_lower_terminal (K : ℕ) (hK : 1 ≤ K) {M h : ℝ} (hMn : M ≤ n)
    (D : Decision n) (u : OfferSample (CompleteEdge n)) (ht : ∀ e, (u e).1 ≤ 1)
    (hspan : (selectedGraph n (shadowPurchasedList D u)).Connected) :
    virtualComponentCount (inclusiveVirtualReplay K M (projectSpanningDecision D) h u) ≤
      ((shadowPurchasedList D u).filter fun e => !(shadowKept h M u e)).length+1 := by
  rw [projected_auxiliary_is_kept_shadow K hMn D u ht]
  exact actual_shadow_deletion_component_bound K hK _ (shadowKept h M u) hspan

#print axioms projected_actual_lower_terminal
