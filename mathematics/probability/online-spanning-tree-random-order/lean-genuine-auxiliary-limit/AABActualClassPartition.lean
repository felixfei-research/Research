import AABActualDriftJoin

open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1700000
variable {n K : ℕ}

def vertexSize (b : VirtualPartition n) (x : Fin n) : ℕ := (blockMembers b (b x)).card

theorem smallClass_iff_size (b : VirtualPartition n) (i : Fin K) (x : Fin n) :
    x ∈ smallClass b i ↔ vertexSize b x = i.val+1 := by simp [smallClass,vertexSize]

theorem giantClass_iff_size (b : VirtualPartition n) (x : Fin n) :
    x ∈ giantClass b K ↔ K < vertexSize b x := by simp [giantClass,vertexSize]

theorem vertexSize_big_iff_none (b : VirtualPartition n) (hb : validVirtual b K) (x : Fin n) :
    K < vertexSize b x ↔ b x = none := by
  change K < (blockMembers b (b x)).card ↔ _
  cases he : b x with
  | none =>
    constructor
    · intro _; rfl
    · intro _
      have hp := actualMergeLabels_positive b x
      rw [he] at hp
      exact hb.1.elim (fun hz => False.elim ((ne_of_gt hp) hz)) id
  | some j =>
    constructor
    · intro hh; exact False.elim ((not_lt_of_ge (hb.2 j)) hh)
    · intro hh; cases hh

theorem classEdges_small_iff (b : VirtualPartition n) (i j : Fin K) (e : CompleteEdge n) :
    e ∈ classEdges b K (Sum.inl (i,j)) ↔
      i ≤ j ∧ b e.val.1 ≠ b e.val.2 ∧
      min (vertexSize b e.val.1) (vertexSize b e.val.2) = i.val+1 ∧
      max (vertexSize b e.val.1) (vertexSize b e.val.2) = j.val+1 := by
  have hsize : b e.val.1 = b e.val.2 → vertexSize b e.val.1 = vertexSize b e.val.2 := by
    intro he; unfold vertexSize; rw [he]
  simp only [classEdges]
  by_cases h : i < j
  · rw [if_pos h,mem_cutEdges]
    simp only [smallClass_iff_size]
    have h' : i.val < j.val := h
    have hl : i ≤ j := h.le
    rcases le_total (vertexSize b e.val.1) (vertexSize b e.val.2) with hh | hh
    · rw [min_eq_left hh,max_eq_right hh]
      constructor
      · rintro (⟨h1,h2⟩ | ⟨h1,h2⟩)
        · exact ⟨hl, fun he => by have := hsize he; omega, h1,h2⟩
        · omega
      · rintro ⟨_,_,h1,h2⟩; exact Or.inl ⟨h1,h2⟩
    · rw [min_eq_right hh,max_eq_left hh]
      constructor
      · rintro (⟨h1,h2⟩ | ⟨h1,h2⟩)
        · omega
        · exact ⟨hl, fun he => by have := hsize he; omega, h2,h1⟩
      · rintro ⟨_,_,h1,h2⟩; exact Or.inr ⟨h2,h1⟩
  · rw [if_neg h]
    by_cases he : i=j
    · subst j
      simp only [if_true,eligibleWithin,Finset.mem_filter,mem_cutEdges, smallClass_iff_size,or_self,
        le_refl,true_and]
      rcases le_total (vertexSize b e.val.1) (vertexSize b e.val.2) with hl | hl
      · rw [min_eq_left hl,max_eq_right hl]; tauto
      · rw [min_eq_right hl,max_eq_left hl]; tauto
    · rw [if_neg he]
      have hn : ¬i≤j := fun hij => he (le_antisymm hij (le_of_not_gt h))
      simp [hn]

theorem classEdges_giant_iff (b : VirtualPartition n) (j : Fin K) (e : CompleteEdge n) :
    e ∈ classEdges b K (Sum.inr j) ↔
    K < max (vertexSize b e.val.1) (vertexSize b e.val.2) ∧
      min (vertexSize b e.val.1) (vertexSize b e.val.2) = j.val+1 := by
  change e ∈ cutEdges (giantClass b K) (smallClass b j) ↔ _
  rw [mem_cutEdges]
  simp only [smallClass_iff_size,giantClass_iff_size]
  have hj := j.isLt
  rcases le_total (vertexSize b e.val.1) (vertexSize b e.val.2) with hh | hh
  · rw [min_eq_left hh,max_eq_right hh]
    constructor
    · rintro (⟨h1,h2⟩ | ⟨h1,h2⟩)
      · omega
      · exact ⟨h2,h1⟩
    · rintro ⟨h1,h2⟩; exact Or.inr ⟨h2,h1⟩
  · rw [min_eq_right hh,max_eq_left hh]
    constructor
    · rintro (⟨h1,h2⟩ | ⟨h1,h2⟩)
      · exact ⟨h1,h2⟩
      · omega
    · exact Or.inl

theorem classEdges_active_existsUnique (b : VirtualPartition n) (hb : validVirtual b K)
    (e : CompleteEdge n) (he : b e.val.1 ≠ b e.val.2) :
    ∃! a : ActiveType K, e ∈ classEdges b K a := by
  let x := vertexSize b e.val.1
  let y := vertexSize b e.val.2
  have hx : 0 < x := actualMergeLabels_positive b e.val.1
  have hy : 0 < y := actualMergeLabels_positive b e.val.2
  have hmin : min x y ≤ K := by
    by_contra hm
    have hmx : K < x := (lt_of_not_ge hm).trans_le (min_le_left _ _)
    have hmy : K < y := (lt_of_not_ge hm).trans_le (min_le_right _ _)
    exact he (((vertexSize_big_iff_none b hb e.val.1).mp hmx).trans
      ((vertexSize_big_iff_none b hb e.val.2).mp hmy).symm)
  have hm0 : 0 < min x y := lt_min hx hy
  let i : Fin K := ⟨min x y - 1,by omega⟩
  have hi : min x y = i.val+1 := by dsimp [i]; omega
  by_cases hmax : max x y ≤ K
  · have hM0 : 0 < max x y := hx.trans_le (le_max_left _ _)
    let j : Fin K := ⟨max x y - 1,by omega⟩
    have hj : max x y = j.val+1 := by dsimp [j]; omega
    have hij : i ≤ j := by
      change i.val ≤ j.val
      have hmM : min x y ≤ max x y := (min_le_left _ _).trans (le_max_left _ _)
      omega
    refine ⟨Sum.inl (i,j),(classEdges_small_iff b i j e).mpr ⟨hij,he,hi,hj⟩,?_⟩
    intro a ha
    cases a with
    | inl ij =>
      obtain ⟨i',j'⟩ := ij
      obtain ⟨_,_,hi',hj'⟩ := (classEdges_small_iff b i' j' e).mp ha
      change min x y = i'.val + 1 at hi'
      change max x y = j'.val + 1 at hj'
      have hiE : i'=i := Fin.ext (by omega)
      have hjE : j'=j := Fin.ext (by omega)
      simp [hiE,hjE]
    | inr j' =>
      have ht := ((classEdges_giant_iff b j' e).mp ha).1
      exact False.elim ((not_lt_of_ge hmax) ht)
  · have hmax' : K < max x y := lt_of_not_ge hmax
    refine ⟨Sum.inr i, (classEdges_giant_iff b i e).mpr ⟨hmax',hi⟩,?_⟩
    intro a ha
    cases a with
    | inl ij =>
      obtain ⟨i',j'⟩ := ij
      have hj' := ((classEdges_small_iff b i' j' e).mp ha).2.2.2
      change max x y = j'.val+1 at hj'
      have hjK := j'.isLt
      omega
    | inr i' =>
      have hi' := ((classEdges_giant_iff b i' e).mp ha).2
      change min x y = i'.val+1 at hi'
      have hiE : i'=i := Fin.ext (by omega)
      simp [hiE]

theorem classEdges_inactive_none (b : VirtualPartition n)
    (e : CompleteEdge n) (he : b e.val.1 = b e.val.2) (a : ActiveType K) :
    e ∉ classEdges b K a := by
  have hsize : vertexSize b e.val.1 = vertexSize b e.val.2 := by unfold vertexSize; rw [he]
  intro hs
  cases a with
  | inl ij => exact ((classEdges_small_iff b ij.1 ij.2 e).mp hs).2.1 he
  | inr j =>
    obtain ⟨h1,h2⟩ := (classEdges_giant_iff b j e).mp hs
    rw [hsize,max_self] at h1
    rw [hsize,min_self] at h2
    have h3 := j.isLt
    omega
