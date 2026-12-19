import AABPhysicalPool
import AABRepairForest

open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators Interval Topology
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1700000
variable {n : ℕ}

def graphLabels (G : SimpleGraph (Fin n)) (b : VirtualPartition n) : Prop :=
  ∀ x y, b x = b y ↔ G.Reachable x y

theorem graphLabels_initial (n : ℕ) : graphLabels (⊥ : SimpleGraph (Fin n)) (initialPartition n) := by
  intro x y
  simp [initialPartition,SimpleGraph.reachable_bot]

theorem physicalStep_graphLabels {G : SimpleGraph (Fin n)} {b : VirtualPartition n}
    (hb : graphLabels G b) (x y : Fin n) :
    graphLabels (G ⊔ singletonEdge x y) (physicalStep b x y) := by
  intro u v
  by_cases hxy : G.Reachable x y
  · have he := (hb x y).mpr hxy
    have hs : physicalStep b x y = b := by
      funext z
      unfold physicalStep mergeLabels
      rw [← he]
      by_cases hz : b z=b x <;> simp [hz]
    have hG : (G ⊔ singletonEdge x y).Reachable u v ↔ G.Reachable u v := by
      constructor
      · intro h
        rw [reachable_iff_reflTransGen] at h
        induction h with
        | refl => exact .rfl
        | @tail b' c _ hbc ih =>
          change G.Adj b' c ∨ (singletonEdge x y).Adj b' c at hbc
          rcases hbc with hbc | hbc
          · exact ih.trans hbc.reachable
          · exact ih.trans ((singletonEdge_adj hbc).elim (fun ⟨p,q⟩ => p ▸ q ▸ hxy)
              (fun ⟨p,q⟩ => p ▸ q ▸ hxy.symm))
      · intro h
        exact h.mono le_sup_left
    rw [hs,hG]
    exact hb u v
  · have hdiff : b x ≠ b y := fun he => hxy ((hb x y).mp he)
    have hb' : (physicalStep b x y) u = (physicalStep b x y) v ↔
        b u = b v ∨ (b u = b x ∧ b v = b y) ∨ (b u = b y ∧ b v = b x) := by
      unfold physicalStep mergeLabels
      by_cases hu : b u=b x <;> by_cases hu' : b u=b y <;>
        by_cases hv : b v=b x <;> by_cases hv' : b v=b y <;>
        simp_all [eq_comm]
    rw [hb',hb u v,hb u x,hb v y,hb u y,hb v x]
    constructor
    · intro h
      have hxy' : x ≠ y := fun h => hxy (h ▸ SimpleGraph.Reachable.rfl)
      have hEdge : (G ⊔ singletonEdge x y).Reachable x y :=
        (show (G ⊔ singletonEdge x y).Adj x y from Or.inr (by simp [singletonEdge,fromEdgeSet_adj,hxy'])).reachable
      rcases h with h | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · exact h.mono le_sup_left
      · exact (h₁.mono le_sup_left).trans (hEdge.trans (h₂.symm.mono le_sup_left))
      · exact (h₁.mono le_sup_left).trans (hEdge.symm.trans (h₂.symm.mono le_sup_left))
    · intro h
      rcases single_route_classification G hxy h with h | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨h₁,h₂.symm⟩)
      · exact Or.inr (Or.inr ⟨h₁,h₂.symm⟩)

def physicalVirtualPay (K : ℕ) (M : ℝ) (D : Decision n) (u : OfferSample (CompleteEdge n))
    (b : VirtualPartition n) (e : CompleteEdge n) : Prop :=
  (u e).2 ≤ M/n ∧ D e ((u e).1,priorOffers (u e).1 u,poolPhysical K b,(u e).2) = true ∧
    poolPhysical K b e.val.1 ≠ poolPhysical K b e.val.2

def physicalReplayStep (K : ℕ) (M : ℝ) (D : Decision n) (u : OfferSample (CompleteEdge n))
    (s : VirtualPartition n × SimpleGraph (Fin n)) (e : CompleteEdge n) :
    VirtualPartition n × SimpleGraph (Fin n) :=
  if physicalVirtualPay K M D u s.1 e then
    (physicalStep s.1 e.val.1 e.val.2, s.2 ⊔ singletonEdge e.val.1 e.val.2)
  else s

theorem replayStep_phys_pool (K : ℕ) (M : ℝ) (D : Decision n) (u : OfferSample (CompleteEdge n))
    (s : VirtualPartition n × SimpleGraph (Fin n)) (e : CompleteEdge n)
    (hraw : rawPhysical s.1) (hG : graphLabels s.2 s.1) (hA : s.2.IsAcyclic) :
    let t := physicalReplayStep K M D u s e
    rawPhysical t.1 ∧ graphLabels t.2 t.1 ∧ t.2.IsAcyclic ∧
      poolPhysical K t.1 = virtualAdvance K M D u (poolPhysical K s.1) e := by
  classical
  dsimp only
  unfold physicalReplayStep
  split
  · rename_i h
    refine ⟨physicalStep_raw _ hraw _ _,physicalStep_graphLabels hG _ _, ?_,?_⟩
    · refine single_intercomponent_forest hA (fun hr => h.2.2 ?_)
      have he := (hG _ _).mpr hr
      unfold poolPhysical
      rw [he]
    · unfold virtualAdvance virtualAccept
      rw [if_pos ⟨h.1,h.2.1⟩]
      exact poolPhysical_step_comm _ hraw K _ _
  · rename_i h
    refine ⟨hraw,hG,hA, ?_⟩
    unfold virtualAdvance virtualAccept
    split
    · rename_i h'
      have he : poolPhysical K s.1 e.val.1 = poolPhysical K s.1 e.val.2 := by
        by_contra hn
        exact h ⟨h'.1,h'.2,hn⟩
      simp [virtualMerge,he]
    · rfl

theorem actual_cheap_virtual_replay_exact_physical (K : ℕ) (hK : 1 ≤ K) (M : ℝ) (D : Decision n)
    (u : OfferSample (CompleteEdge n)) (a : ℝ) :
    let s := ((sortedOfferEdges u).filter (fun e => (u e).1 ≤ a)).foldl
      (physicalReplayStep K M D u) (initialPartition n,⊥)
    rawPhysical s.1 ∧ graphLabels s.2 s.1 ∧ s.2.IsAcyclic ∧
      poolPhysical K s.1 = inclusiveVirtualReplay K M D a u := by
  have hFold (L : List (CompleteEdge n)) (s : VirtualPartition n × SimpleGraph (Fin n))
      (hraw : rawPhysical s.1) (hG : graphLabels s.2 s.1) (hA : s.2.IsAcyclic) :
      let t := L.foldl (physicalReplayStep K M D u) s
      rawPhysical t.1 ∧ graphLabels t.2 t.1 ∧ t.2.IsAcyclic ∧
        poolPhysical K t.1 = L.foldl (virtualAdvance K M D u) (poolPhysical K s.1) := by
    induction L generalizing s with
    | nil => exact ⟨hraw,hG,hA,rfl⟩
    | cons e L ih =>
      rw [List.foldl_cons]
      obtain ⟨hv,hG',hA',hp⟩ := replayStep_phys_pool K M D u s e hraw hG hA
      have h := ih _ hv hG' hA'
      rw [List.foldl_cons,← hp]
      exact h
  dsimp only
  have h := hFold ((sortedOfferEdges u).filter (fun e => (u e).1 ≤ a)) (initialPartition n,⊥)
    (fun _ => Option.some_ne_none _) (graphLabels_initial n) isAcyclic_bot
  rw [poolPhysical_init n K hK] at h
  exact h

#print axioms actual_cheap_virtual_replay_exact_physical
