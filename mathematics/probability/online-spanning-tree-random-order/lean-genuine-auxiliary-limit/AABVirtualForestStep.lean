import AABVirtualTypeRates

open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1700000

variable {n K : ℕ}

abbrev VirtualPartition (n : ℕ) := Fin n → Option (Fin n)

def initialPartition (n : ℕ) : VirtualPartition n := some

def goodGiant (b : VirtualPartition n) (K : ℕ) : Prop :=
  (blockMembers b none).card = 0 ∨ K < (blockMembers b none).card

def mergeLabels (b : VirtualPartition n) (a d z : Option (Fin n)) : VirtualPartition n :=
  fun x => if b x = a ∨ b x = d then z else b x

def virtualMerge (b : VirtualPartition n) (K : ℕ) (a d : Option (Fin n)) : VirtualPartition n :=
  if a=d then b
  else if a=none ∨ d=none then mergeLabels b a d none
  else if (blockMembers b a).card + (blockMembers b d).card ≤ K
    then mergeLabels b a d a else mergeLabels b a d none

theorem mergeLabels_unaffected (b : VirtualPartition n) (a d z q : Option (Fin n))
    (hqa : q ≠ a) (hqd : q ≠ d) (hqz : q ≠ z) :
    blockMembers (mergeLabels b a d z) q = blockMembers b q := by
  ext x
  simp only [blockMembers,mem_filter,Finset.mem_univ,true_and,mergeLabels]
  split
  · rename_i hx
    simp only [Ne.symm hqz,false_iff]
    exact fun hh => hx.elim (fun h => hqa (hh.symm.trans h)) (fun h => hqd (hh.symm.trans h))
  · rfl

theorem mergeLabels_deleted (b : VirtualPartition n) (a d z q : Option (Fin n))
    (hq : q = a ∨ q = d) (hqz : q ≠ z) :
    blockMembers (mergeLabels b a d z) q = ∅ := by
  ext x
  simp only [blockMembers,mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false,mergeLabels]
  split
  · exact hqz.symm
  · rename_i hx
    intro hh
    exact hx (hq.elim (fun ha => Or.inl (hh.trans ha)) (fun hd => Or.inr (hh.trans hd)))

theorem mergeLabels_new_members (b : VirtualPartition n) (a d z : Option (Fin n)) :
    blockMembers (mergeLabels b a d z) z = blockMembers b a ∪ blockMembers b d ∪ blockMembers b z := by
  ext x
  simp only [blockMembers,mem_filter,Finset.mem_univ,true_and,Finset.mem_union,mergeLabels]
  split <;> tauto

theorem blockMembers_disjoint (b : VirtualPartition n) {q r : Option (Fin n)} (hq : q ≠ r) :
    Disjoint (blockMembers b q) (blockMembers b r) := by
  apply Finset.disjoint_left.mpr
  intro x h₁ h₂
  have h1 : b x = q := by simpa [blockMembers] using h₁
  have h2 : b x = r := by simpa [blockMembers] using h₂
  exact hq (h1.symm.trans h2)

theorem small_virtual_merge_member_sizes (b : VirtualPartition n)
    (a d : Option (Fin n)) (had : a ≠ d) :
    (blockMembers (mergeLabels b a d a) a).card =
        (blockMembers b a).card+(blockMembers b d).card ∧
    blockMembers (mergeLabels b a d a) d = ∅ := by
  refine ⟨?_,mergeLabels_deleted b a d a d (Or.inr rfl) had.symm⟩
  rw [mergeLabels_new_members]
  have he : (blockMembers b a ∪ blockMembers b d) ∪ blockMembers b a =
      blockMembers b a ∪ blockMembers b d := by
    ext x
    simp only [Finset.mem_union]
    tauto
  rw [he,Finset.card_union_of_disjoint (blockMembers_disjoint b had)]

theorem overflow_virtual_merge_giant (b : VirtualPartition n)
    (a d : Option (Fin n)) (had : a ≠ d) (ha : a ≠ none) (hd : d ≠ none) :
    (blockMembers (mergeLabels b a d none) none).card =
        (blockMembers b a).card+(blockMembers b d).card+(blockMembers b none).card := by
  rw [mergeLabels_new_members,Finset.card_union_of_disjoint,Finset.card_union_of_disjoint
    (blockMembers_disjoint b had)]
  exact Finset.disjoint_union_left.mpr
      ⟨blockMembers_disjoint b ha,blockMembers_disjoint b hd⟩

theorem virtualMerge_good_giant (b : VirtualPartition n) (K : ℕ)
    (a d : Option (Fin n)) (h : goodGiant b K)
    (ha0 : 0 < (blockMembers b a).card) (hd0 : 0 < (blockMembers b d).card) : goodGiant (virtualMerge b K a d) K := by
  classical
  unfold virtualMerge
  split
  · exact h
  · rename_i had
    split
    · rename_i hG
      unfold goodGiant at h ⊢
      rw [mergeLabels_new_members]
      rcases h with hz | hl
      · exfalso
        rcases hG with rfl | rfl
        · simp [hz] at ha0
        · simp [hz] at hd0
      · exact Or.inr (hl.trans_le (Finset.card_le_card (Finset.subset_union_right)))
    · rename_i hG
      split
      · have ha : a ≠ none := fun ha => hG (Or.inl ha)
        have hd : d ≠ none := fun hd => hG (Or.inr hd)
        unfold goodGiant
        rw [mergeLabels_unaffected b a d a none ha.symm hd.symm ha.symm]
        exact h
      · rename_i hlarge
        have ha : a ≠ none := fun ha => hG (Or.inl ha)
        have hd : d ≠ none := fun hd => hG (Or.inr hd)
        exact Or.inr (by rw [overflow_virtual_merge_giant b a d had ha hd]; omega)

def validVirtual (b : VirtualPartition n) (K : ℕ) : Prop :=
  goodGiant b K ∧ ∀ j : Fin n, (blockMembers b (some j)).card ≤ K

theorem validVirtual_initial (n K : ℕ) (hK : 1 ≤ K) : validVirtual (initialPartition n) K := by
  constructor
  · exact Or.inl (by simp [initialPartition,blockMembers])
  · intro j
    have he : blockMembers (initialPartition n) (some j) = {j} := by
      ext x
      simp [initialPartition,blockMembers]
    rw [he,Finset.card_singleton]
    exact hK

theorem validVirtual_merge (b : VirtualPartition n) (K : ℕ)
    (a d : Option (Fin n)) (h : validVirtual b K) (ha0 : 0 < (blockMembers b a).card)
    (hd0 : 0 < (blockMembers b d).card) : validVirtual (virtualMerge b K a d) K := by
  refine ⟨virtualMerge_good_giant b K a d h.1 ha0 hd0,?_⟩
  intro j
  unfold virtualMerge
  split
  · exact h.2 j
  · rename_i had
    have hG (z : Option (Fin n)) (hzn : z=none) :
        (blockMembers (mergeLabels b a d z) (some j)).card ≤ K := by
      subst z
      by_cases hq : some j = a ∨ some j = d
      · rw [mergeLabels_deleted b a d none (some j) hq (by simp),Finset.card_empty]
        exact Nat.zero_le _
      · have hq' := not_or.mp hq
        rw [mergeLabels_unaffected b a d none (some j) hq'.1 hq'.2 (by simp)]
        exact h.2 j
    split
    · exact hG none rfl
    · split
      · rename_i hm
        by_cases ha : some j=a
        · rw [ha,(small_virtual_merge_member_sizes b a d had).1]
          exact hm
        · by_cases hd : some j=d
          · rw [hd,(small_virtual_merge_member_sizes b a d had).2,Finset.card_empty]
            exact Nat.zero_le _
          · rw [mergeLabels_unaffected b a d a (some j) ha hd ha]
            exact h.2 j
      · exact hG none rfl

theorem actualMergeLabels_positive (b : VirtualPartition n) (x : Fin n) :
    0 < (blockMembers b (b x)).card :=
  Finset.card_pos.mpr ⟨x,by simp [blockMembers]⟩

#print axioms validVirtual_merge
#print axioms small_virtual_merge_member_sizes
#print axioms overflow_virtual_merge_giant
end AABFluid
