import AABVirtualForestStep

open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1900000

variable {n K : ℕ}

def countAtom (k s : ℕ) : ℝ := if s=k then 1 else 0

theorem virtualState_as_sum (b : VirtualPartition n) (k : Fin K) :
    virtualState b K k = (∑ q : Option (Fin n), countAtom (k.val+1) (blockMembers b q).card)/n := by
  unfold virtualState smallBlocks countAtom
  congr 1
  rw [Finset.sum_ite]
  simp

theorem small_virtualMerge_delta (b : VirtualPartition n) (hn : 0 < n)
    (a d : Option (Fin n)) (had : a ≠ d) (ha : a ≠ none) (hd : d ≠ none)
    (i j : Fin K) (hi : (blockMembers b a).card = i.val+1)
    (hj : (blockMembers b d).card = j.val+1)
    (hm : (blockMembers b a).card + (blockMembers b d).card ≤ K) (k : Fin K) :
    (n:ℝ)*(virtualState (virtualMerge b K a d) K k - virtualState b K k) = smallJump i j k := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hG : ¬(a=none ∨ d=none) := not_or.mpr ⟨ha,hd⟩
  simp only [virtualMerge,if_neg had,if_neg hG,if_pos hm,virtualState_as_sum]
  let key := k.val+1
  let A (q : Option (Fin n)) := countAtom key (blockMembers (mergeLabels b a d a) q).card
  let P (q : Option (Fin n)) := countAtom key (blockMembers b q).card
  let new := countAtom key (i.val+1+(j.val+1))
  have hv (q : Option (Fin n)) :
      A q = P q + (if q=a then new-P a else 0) - (if q=d then P d else 0) := by
    obtain ⟨hs,he⟩ := small_virtual_merge_member_sizes b a d had
    by_cases hqa : q=a
    · subst q
      simp [A,hs,new,hi,hj,had]
    · by_cases hqd : q=d
      · subst q
        have hkey : 0 ≠ key := by dsimp [key]; omega
        simp [A,he,countAtom,hkey,had.symm]
      · simp [A,P,hqa,hqd,mergeLabels_unaffected b a d a q hqa hqd hqa]
  have hsum : (∑ q,A q) = (∑ q,P q) + new - P a - P d := by
    simp_rw [hv,Finset.sum_sub_distrib,Finset.sum_add_distrib]
    simp
    ring
  change (n:ℝ)*((∑ q,A q)/n-(∑ q,P q)/n) = _
  rw [hsum]
  have hi' : countAtom key (i.val+1) = atom i k := by
    unfold countAtom atom
    have h : i.val+1 = key ↔ k=i := by
      dsimp [key]
      constructor
      · intro h; exact Fin.ext (by omega)
      · rintro rfl; rfl
    simp only [h]
  have hj' : countAtom key (j.val+1) = atom j k := by
    unfold countAtom atom
    have h : j.val+1 = key ↔ k=j := by
      dsimp [key]
      constructor
      · intro h; exact Fin.ext (by omega)
      · rintro rfl; rfl
    simp only [h]
  have hnew : new = mergedAtom i j k := by
    simp [new,countAtom,key,mergedAtom,eq_comm]
  rw [hnew,show P a = atom i k by change countAtom key (blockMembers b a).card = _; rw [hi,hi'],show P d = atom j k by change countAtom key (blockMembers b d).card = _; rw [hj,hj']]
  unfold smallJump
  field_simp
  ring

theorem inactive_giant_atom {b : VirtualPartition n} (h : goodGiant b K) (k : Fin K) :
    countAtom (k.val+1) (blockMembers b none).card = 0 := by
  unfold countAtom
  apply if_neg
  rcases h with he | he
  · rw [he]
    omega
  · omega

theorem merge_to_giant_delta (b : VirtualPartition n) (hn : 0 < n)
    (a d : Option (Fin n)) (had : a ≠ d)
    (hold : goodGiant b K) (hnew : goodGiant (mergeLabels b a d none) K) (k : Fin K) :
    (n:ℝ)*(virtualState (mergeLabels b a d none) K k - virtualState b K k) =
      -countAtom (k.val+1) (blockMembers b a).card - countAtom (k.val+1) (blockMembers b d).card := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  let key := k.val+1
  let A (q : Option (Fin n)) := countAtom key (blockMembers (mergeLabels b a d none) q).card
  let P (q : Option (Fin n)) := countAtom key (blockMembers b q).card
  have h0 : P none = 0 := inactive_giant_atom hold k
  have h0' : A none = 0 := inactive_giant_atom hnew k
  have hv (q : Option (Fin n)) :
      A q = P q - (if q=a then P a else 0) - (if q=d then P d else 0) := by
    by_cases hqn : q=none
    · subst q
      by_cases ha : a=none <;> by_cases hd : d=none <;> simp [ha,hd,h0,h0',eq_comm]
    · by_cases hqa : q=a
      · subst q
        have hh := mergeLabels_deleted b a d none a (Or.inl rfl) hqn
        have hkey : 0 ≠ key := by dsimp [key]; omega
        simp [A,hh,countAtom,hkey,had]
      · by_cases hqd : q=d
        · subst q
          have hh := mergeLabels_deleted b a d none d (Or.inr rfl) hqn
          have hkey : 0 ≠ key := by dsimp [key]; omega
          simp [A,hh,countAtom,hkey,had.symm]
        · simp [A,P,hqa,hqd,mergeLabels_unaffected b a d none q hqa hqd hqn]
  have hsum : (∑ q,A q) = (∑ q,P q) - P a - P d := by
    simp_rw [hv,Finset.sum_sub_distrib]
    simp
  simp only [virtualState_as_sum]
  change (n:ℝ)*((∑ q,A q)/n-(∑ q,P q)/n) = -P a - P d
  rw [hsum]
  field_simp
  ring

theorem countAtom_eq_atom (i k : Fin K) : countAtom (k.val+1) (i.val+1) = atom i k := by
  unfold countAtom atom
  have h : i.val+1 = k.val+1 ↔ k=i := by
    constructor
    · intro h; exact Fin.ext (by omega)
    · rintro rfl; rfl
  simp only [h]

theorem overflow_virtualMerge_delta (b : VirtualPartition n) (hn : 0 < n)
    (a d : Option (Fin n)) (had : a ≠ d) (ha : a ≠ none) (hd : d ≠ none)
    (i j : Fin K) (hi : (blockMembers b a).card = i.val+1)
    (hj : (blockMembers b d).card = j.val+1)
    (hm : K < (blockMembers b a).card + (blockMembers b d).card) (k : Fin K)
    (hold : goodGiant b K) :
    (n:ℝ)*(virtualState (virtualMerge b K a d) K k - virtualState b K k) = smallJump i j k := by
  have hG : ¬(a=none ∨ d=none) := not_or.mpr ⟨ha,hd⟩
  have hnew : goodGiant (mergeLabels b a d none) K := by
    refine Or.inr ?_
    rw [overflow_virtual_merge_giant b a d had ha hd]
    omega
  simp only [virtualMerge,if_neg had,if_neg hG,if_neg (not_le_of_gt hm)]
  rw [merge_to_giant_delta b hn a d had hold hnew k,hi,hj,countAtom_eq_atom,countAtom_eq_atom]
  have hk : k.val+1 ≠ i.val+1+(j.val+1) := by
    rw [hi,hj] at hm
    omega
  simp [smallJump,mergedAtom,hk]

theorem giant_virtualMerge_delta (b : VirtualPartition n) (hn : 0 < n)
    (a d : Option (Fin n)) (had : a ≠ d) (ha : a=none)
    (j : Fin K) (hj : (blockMembers b d).card = j.val+1) (k : Fin K)
    (hold : goodGiant b K) (ha0 : 0 < (blockMembers b a).card) :
    (n:ℝ)*(virtualState (virtualMerge b K a d) K k - virtualState b K k) = giantJump j k := by
  have hG : a=none ∨ d=none := Or.inl ha
  have hd0 : 0 < (blockMembers b d).card := by rw [hj]; omega
  have hnew := virtualMerge_good_giant b K a d hold ha0 hd0
  simp only [virtualMerge,if_neg had,if_pos hG] at hnew ⊢
  rw [merge_to_giant_delta b hn a d had hold hnew k,ha,inactive_giant_atom hold k,hj,
    countAtom_eq_atom,giantJump]
  ring

theorem giant_merge_comm (b : VirtualPartition n) (K : ℕ) (a d : Option (Fin n))
    (ha : a=none ∨ d=none) :
    virtualMerge b K a d = virtualMerge b K d a := by
  by_cases h : a=d
  · simp [h]
  · have h' : d=none ∨ a=none := ha.symm
    simp only [virtualMerge,if_neg h,if_neg (Ne.symm h),if_pos ha,if_pos h']
    funext x
    simp [mergeLabels,or_comm]

theorem smallJump_norm_le_two (i j k : Fin K) : ‖smallJump i j k‖ ≤ 2 := by
  rw [Real.norm_eq_abs,abs_le]
  unfold smallJump mergedAtom atom
  split <;> split <;> split <;> norm_num

theorem giantJump_norm_le_two (i k : Fin K) : ‖giantJump i k‖ ≤ 2 := by
  rw [Real.norm_eq_abs,abs_le]
  unfold giantJump atom
  split <;> norm_num

theorem active_virtual_merge_diff_bound (b : VirtualPartition n) (hn : 0 < n) (h : validVirtual b K)
    (x y : Fin n) (k : Fin K) :
    ‖virtualState (virtualMerge b K (b x) (b y)) K k - virtualState b K k‖ ≤ 2/n := by
  let a := b x
  let d := b y
  have ha0 : 0 < (blockMembers b a).card := actualMergeLabels_positive b x
  have hd0 : 0 < (blockMembers b d).card := actualMergeLabels_positive b y
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have toFin (q : Option (Fin n)) (hq : q≠none) (hP : 0 < (blockMembers b q).card) :
      ∃ i : Fin K,(blockMembers b q).card = i.val+1 := by
    cases q with
    | none => exact False.elim (hq rfl)
    | some j =>
      refine ⟨⟨(blockMembers b (some j)).card-1,?_⟩,?_⟩
      · have hp := h.2 j; omega
      · dsimp; omega
  have ht : ‖(n:ℝ)*(virtualState (virtualMerge b K a d) K k - virtualState b K k)‖ ≤ 2 := by
    by_cases had : a=d
    · simp [virtualMerge,had]
    · by_cases ha : a=none
      · have hd : d ≠ none := fun hd => had (ha.trans hd.symm)
        obtain ⟨j,hj⟩ := toFin d hd hd0
        rw [giant_virtualMerge_delta b hn a d had ha j hj k h.1 ha0]
        exact giantJump_norm_le_two j k
      · by_cases hd : d=none
        · obtain ⟨i,hi⟩ := toFin a ha ha0
          rw [giant_merge_comm b K a d (Or.inr hd),
            giant_virtualMerge_delta b hn d a (Ne.symm had) hd i hi k h.1 hd0]
          exact giantJump_norm_le_two i k
        · obtain ⟨i,hi⟩ := toFin a ha ha0
          obtain ⟨j,hj⟩ := toFin d hd hd0
          by_cases hm : (blockMembers b a).card+(blockMembers b d).card ≤ K
          · rw [small_virtualMerge_delta b hn a d had ha hd i j hi hj hm k]
            exact smallJump_norm_le_two i j k
          · rw [overflow_virtualMerge_delta b hn a d had ha hd i j hi hj (lt_of_not_ge hm) k h.1]
            exact smallJump_norm_le_two i j k
  change ‖virtualState (virtualMerge b K a d) K k - virtualState b K k‖ ≤ _
  rw [le_div_iff₀ hn',mul_comm]
  simpa only [norm_mul,Real.norm_eq_abs,abs_of_nonneg hn'.le] using ht

#print axioms active_virtual_merge_diff_bound
#print axioms overflow_virtualMerge_delta
#print axioms giant_virtualMerge_delta
#print axioms small_virtualMerge_delta
end AABFluid
