import AABPoissonAuxiliaryRandomization
import AABRepairEarlyResidual
import AABShadowDeletion
open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 950000
attribute [local irreducible] actualPoissonVirtualReplay strictMarkedHistory

def poissonPhysicalBuy {n : ℕ} (K : ℕ) (A : PoissonVirtualRule n)
    (S : Finset (CheapPhysicalOffer n)) (b : VirtualPartition n) (z : CheapPhysicalOffer n) : Prop :=
  A z (S.filter (fun w => w.1<z.1)) (poolPhysical K b) = true ∧
    poolPhysical K b z.2.1.val.1 ≠ poolPhysical K b z.2.1.val.2

def poissonPhysicalReplayStep {n : ℕ} (K : ℕ) (A : PoissonVirtualRule n)
    (S : Finset (CheapPhysicalOffer n)) (s : VirtualPartition n × SimpleGraph (Fin n))
    (z : CheapPhysicalOffer n) : VirtualPartition n × SimpleGraph (Fin n) :=
  if poissonPhysicalBuy K A S s.1 z then
    (physicalStep s.1 z.2.1.val.1 z.2.1.val.2, s.2 ⊔ singletonEdge z.2.1.val.1 z.2.1.val.2)
  else s

theorem poissonPhysicalReplay_step_sound {n : ℕ} (K : ℕ) (A : PoissonVirtualRule n)
    (S : Finset (CheapPhysicalOffer n)) (s : VirtualPartition n × SimpleGraph (Fin n))
    (z : CheapPhysicalOffer n) (hraw : rawPhysical s.1) (hG : graphLabels s.2 s.1)
    (hF : s.2.IsAcyclic) :
    let t := poissonPhysicalReplayStep K A S s z
    rawPhysical t.1 ∧ graphLabels t.2 t.1 ∧ t.2.IsAcyclic ∧
      poolPhysical K t.1 = poissonVirtualStep K A S (poolPhysical K s.1) z := by
  unfold poissonPhysicalReplayStep
  dsimp only
  split
  · rename_i he
    refine ⟨physicalStep_raw _ hraw _ _,physicalStep_graphLabels hG _ _,?_,?_⟩
    · refine single_intercomponent_forest hF (fun hr => he.2 ?_)
      have h := (hG _ _).mpr hr
      unfold poolPhysical
      rw [h]
    · unfold poissonVirtualStep
      rw [if_pos he.1]
      exact poolPhysical_step_comm s.1 hraw K _ _
  · rename_i he
    refine ⟨hraw,hG,hF,?_⟩
    unfold poissonVirtualStep
    split
    · rename_i ha
      have h : poolPhysical K s.1 z.2.1.val.1 = poolPhysical K s.1 z.2.1.val.2 := by
        by_contra hne
        exact he ⟨ha,hne⟩
      simp [virtualMerge,h]
    · rfl

def actualPoissonPhysicalReplay {n : ℕ} (K : ℕ) (A : PoissonVirtualRule n)
    (S : Finset (CheapPhysicalOffer n)) : VirtualPartition n×SimpleGraph (Fin n) :=
  (poissonChronologicalOffers S).foldl (poissonPhysicalReplayStep K A S) (initialPartition n,⊥)

theorem actualPoissonPhysicalReplay_sound {n : ℕ} (K : ℕ) (hK : 1≤K) (A : PoissonVirtualRule n)
    (S : Finset (CheapPhysicalOffer n)) :
    let G := actualPoissonPhysicalReplay K A S
    rawPhysical G.1 ∧ graphLabels G.2 G.1 ∧ G.2.IsAcyclic ∧
      poolPhysical K G.1 = actualPoissonVirtualReplay K A S := by
  have H (L : List (CheapPhysicalOffer n)) (s : VirtualPartition n×SimpleGraph (Fin n))
      (hraw : rawPhysical s.1) (hG : graphLabels s.2 s.1) (hF : s.2.IsAcyclic) :
      let t := L.foldl (poissonPhysicalReplayStep K A S) s
      rawPhysical t.1∧graphLabels t.2 t.1∧t.2.IsAcyclic∧
        poolPhysical K t.1 = L.foldl (poissonVirtualStep K A S) (poolPhysical K s.1) := by
    induction L generalizing s with
    | nil => exact ⟨hraw,hG,hF,rfl⟩
    | cons z L ih =>
      obtain ⟨hr,hg,hf,he⟩ := poissonPhysicalReplay_step_sound K A S s z hraw hG hF
      simp only [List.foldl_cons]
      rw [← he]
      exact ih _ hr hg hf
  change rawPhysical (actualPoissonPhysicalReplay K A S).1 ∧ _ ∧ _ ∧ _
  rw [actualPoissonVirtualReplay,← poolPhysical_init n K hK]
  exact H _ _ (fun _ => Option.some_ne_none _) (graphLabels_initial _) isAcyclic_bot

theorem actualPoissonPhysicalReplay_residual {n : ℕ} (K : ℕ) (hK : 1≤K)
    (A : PoissonVirtualRule n) (S : Finset (CheapPhysicalOffer n)) :
    residual (actualPoissonPhysicalReplay K A S).2 ≤
      (virtualComponentCount (actualPoissonVirtualReplay K A S):ℝ)-1 + n/(K+1:ℕ) := by
  let b := (actualPoissonPhysicalReplay K A S).1
  let G := (actualPoissonPhysicalReplay K A S).2
  obtain ⟨hr,hg,hf,hpool⟩ := actualPoissonPhysicalReplay_sound K hK A S
  let B := (physicalBigLabels K b).card
  have hc : components G ≤ virtualComponentCount (actualPoissonVirtualReplay K A S)+B := by
    rw [show components G = virtualComponentCount b from (physical_label_count_components G b hg).symm,
      ← hpool]
    exact physical_pool_count_bound K b hr
  have hb : (B:ℝ)≤(n:ℝ)/(K+1:ℕ) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have H : B*(K+1)≤n := by simpa [Nat.mul_comm,B] using physicalBigLabels_card K b
    exact_mod_cast H
  change (components G:ℝ)-1≤_
  have hcr : (components G:ℝ)≤(virtualComponentCount (actualPoissonVirtualReplay K A S):ℝ)+B := by exact_mod_cast hc
  linarith only [hcr,hb]

theorem physicalPoisson_marked_deletion_bound {n : ℕ} (K : ℕ) (hK : 1≤K)
    (L : List (CheapPhysicalOffer n)) (keep : CheapPhysicalOffer n→Bool)
    (hTree : (selectedGraph n (L.map (fun z => z.2.1))).Connected) :
    virtualComponentCount (((L.filter keep).map (fun z => z.2.1)).foldl
      (followSelectedVirtual K) (initialPartition n)) ≤ (L.filter fun z => !(keep z)).length+1 := by
  let cheap := (L.filter keep).map (fun z => z.2.1)
  let lost := (L.filter fun z => !(keep z)).map (fun z => z.2.1)
  have hsub : selectedGraph n (L.map (fun z => z.2.1))≤selectedGraph n (cheap++lost) := by
    apply selectedGraph_le_of_mem
    intro e he
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp he
    cases H : keep z
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨z,by simp [hz,H],rfl⟩)
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨z,by simp [hz,H],rfl⟩)
  have hc := hTree.mono hsub
  change virtualComponentCount (cheap.foldl (followSelectedVirtual K) (initialPartition n))≤_
  rw [selected_virtual_is_pool K hK]
  have h := (pool_count_le_raw K _).trans (rawFromEdges_removal_count n cheap lost hc)
  simpa [lost] using h

#print axioms actualPoissonPhysicalReplay_residual
#print axioms physicalPoisson_marked_deletion_bound
end AABFluid
