import AABPhysicalReplay

open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators Interval Topology
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1700000
variable {n : ℕ}

theorem raw_block_sizes_sum (b : VirtualPartition n) :
    ∑ i : Option (Fin n),(blockMembers b i).card = n := by
  classical
  have h : ∀ x ∈ (Finset.univ : Finset (Fin n)), b x ∈ (Finset.univ : Finset (Option (Fin n))) :=
    fun _ _ => Finset.mem_univ _
  calc
    _ = ∑ i : Option (Fin n), ((Finset.univ : Finset (Fin n)).filter (fun x => b x=i)).card := by
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      ext x
      simp [blockMembers]
    _ = n := by simpa only [Finset.card_univ,Fintype.card_fin] using (Finset.card_eq_sum_card_fiberwise h).symm

def physicalBigLabels (K : ℕ) (b : VirtualPartition n) : Finset (Option (Fin n)) :=
  Finset.univ.filter (fun i => K < (blockMembers b i).card)

theorem physicalBigLabels_card (K : ℕ) (b : VirtualPartition n) :
    (K+1)*(physicalBigLabels K b).card ≤ n := by
  calc
    _ = ∑ i ∈ physicalBigLabels K b, (K+1) := by simp [Nat.mul_comm]
    _ ≤ ∑ i ∈ physicalBigLabels K b, (blockMembers b i).card := by
      apply Finset.sum_le_sum
      intro i hi
      exact (Finset.mem_filter.mp hi).2
    _ ≤ ∑ i : Option (Fin n), (blockMembers b i).card := by
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = n := raw_block_sizes_sum b

def activePhysicalLabels (b : VirtualPartition n) : Finset (Option (Fin n)) :=
  Finset.univ.filter (fun i => 0 < (blockMembers b i).card)

theorem activePhysicalLabels_iff (b : VirtualPartition n) (i : Option (Fin n)) :
    i ∈ activePhysicalLabels b ↔ ∃ v,b v=i := by
  unfold activePhysicalLabels blockMembers
  simp only [Finset.card_pos,Finset.Nonempty,Finset.mem_filter,Finset.mem_univ,true_and]

theorem physical_pool_count_bound (K : ℕ) (b : VirtualPartition n) (hb : rawPhysical b) :
    virtualComponentCount b ≤ virtualComponentCount (poolPhysical K b)+(physicalBigLabels K b).card := by
  classical
  let small := (activePhysicalLabels b).filter (fun i => (blockMembers b i).card ≤ K)
  have hsubset : small ⊆ activePhysicalLabels (poolPhysical K b) := by
    intro i hi
    obtain ⟨ha,hK⟩ := Finset.mem_filter.mp hi
    obtain ⟨v,hv⟩ := (activePhysicalLabels_iff b i).mp ha
    have hn : i ≠ none := hv ▸ hb v
    have he := poolPhysical_label_members b i hn hK
    exact (activePhysicalLabels_iff _ _).mpr ⟨v,by simp [poolPhysical,hv,not_lt_of_ge hK]⟩
  have he : activePhysicalLabels b = small ∪ physicalBigLabels K b := by
    ext i
    simp only [activePhysicalLabels,physicalBigLabels,small,Finset.mem_filter,Finset.mem_univ,true_and,
      Finset.mem_union]
    omega
  have h2 : (activePhysicalLabels b).card ≤ small.card+(physicalBigLabels K b).card := by
    rw [he]
    exact Finset.card_union_le _ _
  exact h2.trans (Nat.add_le_add_right (Finset.card_le_card hsubset) _)

theorem physical_label_count_components (G : SimpleGraph (Fin n)) (b : VirtualPartition n)
    (hG : graphLabels G b) : virtualComponentCount b = Nat.card G.ConnectedComponent := by
  classical
  let f : G.ConnectedComponent → activePhysicalLabels b :=
    Quot.lift (fun x => ⟨b x,(activePhysicalLabels_iff b (b x)).mpr ⟨x,rfl⟩⟩)
      (fun x y h => Subtype.ext ((hG x y).mpr h))
  have hI : Function.Injective f := by
    intro x y
    induction x using Quot.ind with
    | mk x =>
      induction y using Quot.ind with
      | mk y =>
        intro h
        exact Quot.sound ((hG x y).mp (congrArg Subtype.val h))
  have hS : Function.Surjective f := by
    rintro ⟨i,hi⟩
    obtain ⟨x,hx⟩ := (activePhysicalLabels_iff b i).mp hi
    exact ⟨G.connectedComponentMk x,Subtype.ext hx⟩
  calc
    virtualComponentCount b = Nat.card (activePhysicalLabels b) := by
      change (activePhysicalLabels b).card = Nat.card (activePhysicalLabels b)
      rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    _ = _ := (Nat.card_congr (Equiv.ofBijective f ⟨hI,hS⟩)).symm

theorem actual_virtual_replay_repair_component_bound (K : ℕ) (hK : 1 ≤ K) (M : ℝ) (D : Decision n)
    (u : OfferSample (CompleteEdge n)) (a : ℝ) :
    let s := ((sortedOfferEdges u).filter (fun e => (u e).1 ≤ a)).foldl
      (physicalReplayStep K M D u) (initialPartition n,⊥)
    ∃ B : ℕ, Nat.card s.2.ConnectedComponent ≤ virtualComponentCount (inclusiveVirtualReplay K M D a u)+B ∧
      (K+1)*B ≤ n := by
  dsimp only
  obtain ⟨hraw,hG,_,hpool⟩ := actual_cheap_virtual_replay_exact_physical K hK M D u a
  let s : VirtualPartition n × SimpleGraph (Fin n) :=
    ((sortedOfferEdges u).filter (fun e => (u e).1 ≤ a)).foldl
      (physicalReplayStep K M D u) (initialPartition n,⊥)
  refine ⟨(physicalBigLabels K s.1).card, ?_,physicalBigLabels_card K s.1⟩
  rw [← physical_label_count_components _ _ hG,← hpool]
  exact physical_pool_count_bound K _ hraw

#print axioms actual_virtual_replay_repair_component_bound
