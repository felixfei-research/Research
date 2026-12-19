import AABActualFluidLimit

open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl
open scoped ENNReal NNReal BigOperators Interval Topology
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1700000
variable {n K : ℕ}

def rawPhysical (b : VirtualPartition n) := ∀ x, b x ≠ none

def poolPhysical (K : ℕ) (b : VirtualPartition n) : VirtualPartition n :=
  fun x => if K < (blockMembers b (b x)).card then none else b x

def physicalStep (b : VirtualPartition n) (x y : Fin n) : VirtualPartition n :=
  mergeLabels b (b x) (b y) (b x)

theorem physicalStep_raw (b : VirtualPartition n) (hb : rawPhysical b) (x y : Fin n) :
    rawPhysical (physicalStep b x y) := by
  intro v
  unfold physicalStep mergeLabels
  split
  · exact hb x
  · exact hb v

theorem poolPhysical_init (n K : ℕ) (hK : 1 ≤ K) :
    poolPhysical K (initialPartition n) = initialPartition n := by
  funext x
  have he : blockMembers (initialPartition n) ((initialPartition n) x) = {x} := by
    ext v
    simp [blockMembers,initialPartition]
  simp [poolPhysical,he,not_lt_of_ge hK]

theorem poolPhysical_label_members (b : VirtualPartition n) (i : Option (Fin n)) (hi : i ≠ none)
    (hK : (blockMembers b i).card ≤ K) :
    blockMembers (poolPhysical K b) i = blockMembers b i := by
  ext v
  simp only [blockMembers,Finset.mem_filter,Finset.mem_univ,true_and]
  by_cases hv : b v=i
  · simp [poolPhysical,hv,not_lt_of_ge hK]
  · have he : poolPhysical K b v ≠ i := by
      unfold poolPhysical
      split
      · exact hi.symm
      · exact hv
    simp [he,hv]

theorem poolPhysical_step_comm (b : VirtualPartition n) (hb : rawPhysical b) (K : ℕ) (x y : Fin n) :
    poolPhysical K (physicalStep b x y) = virtualMerge (poolPhysical K b) K
      (poolPhysical K b x) (poolPhysical K b y) := by
  classical
  let a := b x
  let d := b y
  let p := poolPhysical K b
  let sa := (blockMembers b a).card
  let sd := (blockMembers b d).card
  have ha : a ≠ none := hb x
  have hd : d ≠ none := hb y
  change poolPhysical K (mergeLabels b a d a) = virtualMerge p K (p x) (p y)
  by_cases had : a=d
  · have hraw : mergeLabels b a d a = b := by
      funext v
      unfold mergeLabels
      simpa [← had] using (fun hv : b v = a => hv.symm)
    have hpool : p x=p y := by unfold p poolPhysical; rw [show b x=b y from had]
    rw [hraw]
    simp [virtualMerge,hpool,p]
  · have hsize : (blockMembers (mergeLabels b a d a) a).card = sa+sd :=
      (small_virtual_merge_member_sizes b a d had).1
    have hpX : p x = if K < sa then none else a := rfl
    have hpY : p y = if K < sd then none else d := rfl
    have hTouch (v : Fin n) (hv : b v=a ∨ b v=d) :
        poolPhysical K (mergeLabels b a d a) v = if K < sa+sd then none else a := by
      have hpv : mergeLabels b a d a v = a := by simp [mergeLabels,hv]
      simp only [poolPhysical,hpv,hsize]
    have hOther (v : Fin n) (hv : ¬(b v=a ∨ b v=d)) :
        poolPhysical K (mergeLabels b a d a) v = p v := by
      have hpv : mergeLabels b a d a v = b v := by simp [mergeLabels,hv]
      have qA : b v ≠ a := fun he => hv (Or.inl he)
      have qD : b v ≠ d := fun he => hv (Or.inr he)
      simp only [p,poolPhysical,hpv,mergeLabels_unaffected b a d a (b v) qA qD qA]
    have hSmallMember {v : Fin n} {j : Option (Fin n)} (hj : j ≠ none) :
        p v = j → b v = j := by
      unfold p poolPhysical
      split
      · intro h; exact False.elim (hj h.symm)
      · exact id
    funext v
    by_cases hA : K < sa
    · rw [hpX,if_pos hA,hpY]
      by_cases hD : K < sd
      · rw [if_pos hD]
        simp only [virtualMerge,if_pos rfl]
        by_cases hv : b v=a ∨ b v=d
        · rw [hTouch v hv, if_pos (by omega)]
          unfold p poolPhysical
          rcases hv with h | h <;> simp [h,← show sa=(blockMembers b a).card from rfl,← show sd=(blockMembers b d).card from rfl,hA,hD]
        · exact hOther v hv
      · rw [if_neg hD]
        simp only [virtualMerge,if_neg hd.symm,Or.inl rfl,if_true]
        by_cases hv : b v=a ∨ b v=d
        · rw [hTouch v hv, if_pos (by omega)]
          rcases hv with h | h
          · have e : p v = none := by simp [p,poolPhysical,h,← show sa=(blockMembers b a).card from rfl,hA]
            simp [mergeLabels,e]
          · have e : p v = d := by simp [p,poolPhysical,h,← show sd=(blockMembers b d).card from rfl,hD]
            simp [mergeLabels,e]
        · rw [hOther v hv]
          by_cases h : p v = none
          · simp [mergeLabels,h]
          · have h' : p v ≠ d := fun he => hv (Or.inr (hSmallMember hd he))
            simp [mergeLabels,h,h']
    · rw [hpX,if_neg hA,hpY]
      by_cases hD : K < sd
      · rw [if_pos hD]
        simp only [virtualMerge,if_neg ha,Or.inr rfl,if_true]
        by_cases hv : b v=a ∨ b v=d
        · rw [hTouch v hv,if_pos (by omega)]
          rcases hv with h | h
          · have e : p v = a := by simp [p,poolPhysical,h,← show sa=(blockMembers b a).card from rfl,hA]
            simp [mergeLabels,e]
          · have e : p v = none := by simp [p,poolPhysical,h,← show sd=(blockMembers b d).card from rfl,hD]
            simp [mergeLabels,e]
        · rw [hOther v hv]
          by_cases h : p v = none
          · simp [mergeLabels,h]
          · have h' : p v ≠ a := fun he => hv (Or.inl (hSmallMember ha he))
            simp [mergeLabels,h,h']
      · rw [if_neg hD]
        have ea : (blockMembers p a).card = sa :=
          congrArg Finset.card (poolPhysical_label_members b a ha (le_of_not_gt hA))
        have ed : (blockMembers p d).card = sd :=
          congrArg Finset.card (poolPhysical_label_members b d hd (le_of_not_gt hD))
        simp only [virtualMerge, if_neg had, not_or.mpr ⟨ha,hd⟩,if_false,ea,ed]
        by_cases hv : b v=a ∨ b v=d
        · rw [hTouch v hv]
          have hep : p v=a ∨ p v=d := by
            rcases hv with h | h
            · exact Or.inl (by simp [p,poolPhysical,h,← show sa=(blockMembers b a).card from rfl,hA])
            · exact Or.inr (by simp [p,poolPhysical,h,← show sd=(blockMembers b d).card from rfl,hD])
          by_cases hs : sa+sd ≤ K
          · simp [hs,not_lt_of_ge hs,mergeLabels,hep]
          · simp [hs,lt_of_not_ge hs,mergeLabels,hep]
        · rw [hOther v hv]
          have hpa : p v ≠ a := fun he => hv (Or.inl (hSmallMember ha he))
          have hpd : p v ≠ d := fun he => hv (Or.inr (hSmallMember hd he))
          split <;> simp [mergeLabels,hpa,hpd]

#print axioms poolPhysical_step_comm
