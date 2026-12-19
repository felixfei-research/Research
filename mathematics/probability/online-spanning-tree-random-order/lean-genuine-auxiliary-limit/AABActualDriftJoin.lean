import AABActualTypeControl

open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1500000
variable {n K : ℕ}

abbrev ActiveType (K : ℕ) := (Fin K × Fin K) ⊕ Fin K

def classEdges (b : VirtualPartition n) (K : ℕ) : ActiveType K → Finset (CompleteEdge n)
  | Sum.inl (i,j) => if i < j then cutEdges (smallClass b i) (smallClass b j)
    else if i = j then eligibleWithin b (smallClass b i) else ∅
  | Sum.inr j => cutEdges (giantClass b K) (smallClass b j)

def classJump (K : ℕ) : ActiveType K → Fin K → ℝ
  | Sum.inl (i,j) => smallJump i j
  | Sum.inr j => giantJump j

def classIdealRate (z : Fin K → ℝ) : ActiveType K → ℝ
  | Sum.inl (i,j) => pairRate z i j
  | Sum.inr j => giantRate z j

theorem smallJump_symm (i j k : Fin K) : smallJump i j k = smallJump j i k := by
  unfold smallJump mergedAtom
  rw [add_comm (i.val+1) (j.val+1)]
  ring

theorem classEdges_delta (b : VirtualPartition n) (hb : validVirtual b K)
    (hn : 0 < n) (a : ActiveType K) (e : CompleteEdge n) (he : e ∈ classEdges b K a) (k : Fin K) :
    (n:ℝ) * (virtualState (virtualMerge b K (b e.val.1) (b e.val.2)) K k -
      virtualState b K k) = classJump K a k := by
  cases a with
  | inl a =>
    obtain ⟨i,j⟩ := a
    change _ = smallJump i j k
    simp only [classEdges] at he
    split at he
    · rename_i hij
      obtain h | h := (mem_cutEdges _ _ _).mp he
      · have hn' : b e.val.1 ≠ b e.val.2 := by
          intro hE
          have h1 := (Finset.mem_filter.mp h.1).2
          have h2 := (Finset.mem_filter.mp h.2).2
          rw [hE,h2] at h1
          exact hij.ne (Fin.ext (by omega))
        exact virtualMerge_exact_smallClass_jump b hb hn i j k h.1 h.2 hn'
      · have hn' : b e.val.1 ≠ b e.val.2 := by
          intro hE
          have h1 := (Finset.mem_filter.mp h.1).2
          have h2 := (Finset.mem_filter.mp h.2).2
          rw [hE,h2] at h1
          exact hij.ne (Fin.ext (by omega))
        exact (virtualMerge_exact_smallClass_jump b hb hn j i k h.1 h.2 hn').trans (smallJump_symm j i k)
    · split at he
      · rename_i h
        subst j
        simp only [eligibleWithin,Finset.mem_filter] at he
        obtain ⟨he,hne⟩ := he
        have hp := ((mem_cutEdges _ _ _).mp he).elim id id
        exact virtualMerge_exact_smallClass_jump b hb hn i i k hp.1 hp.2 hne
      · simp at he
  | inr j =>
    change _ = giantJump j k
    obtain h | h := (mem_cutEdges _ _ _).mp he
    · exact virtualMerge_exact_giantClass_jump b hb hn j k h.1 h.2
    · have hx : b e.val.2 = none := by
        have hx' : K < (blockMembers b (b e.val.2)).card := (Finset.mem_filter.mp h.2).2
        cases hz : b e.val.2
        · rfl
        · rw [hz] at hx'
          exact False.elim (not_lt_of_ge (hb.2 _) hx')
      have hEq := giant_merge_comm b K (b e.val.1) (b e.val.2) (Or.inr hx)
      rw [hEq]
      exact virtualMerge_exact_giantClass_jump b hb hn j k h.2 h.1

theorem classEdges_normalized_error (b : VirtualPartition n) (hn : 0 < n)
    (u : OfferSample (CompleteEdge n)) {t h Δ : ℝ} (ht : t ∈ Set.Icc 0 h) (hh : h < 1)
    (hu : ∀ U V : Finset (Fin n), |unseenCount t (cutEdges U V) u -
      (1-t)*(cutEdges U V).card| ≤ Δ) (a : ActiveType K) :
    |normalizedUnseen n t (classEdges b K a) u - classIdealRate (virtualState b K) a| ≤
      (Δ+(n:ℝ)*(K+1/2))/((1-h)*(n:ℝ)^2) := by
  obtain ⟨hc,hg,hd⟩ := virtual_normalized_eligible_rates b hn u ht hh hu (K:=K)
  have hdom : Δ/((1-h)*(n:ℝ)^2) ≤ (Δ+(n:ℝ)*(K+1/2))/((1-h)*(n:ℝ)^2) := by
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (mul_nonneg (sub_nonneg.mpr hh.le) (sq_nonneg _))
  cases a with
  | inr j => exact (hg j).trans hdom
  | inl a =>
    obtain ⟨i,j⟩ := a
    simp only [classEdges,classIdealRate]
    split
    · rename_i hij
      exact (hc i j hij).trans hdom
    · rename_i hij
      split
      · rename_i hE
        subst j
        exact hd i
      · rename_i hne
        have hΔ : 0 ≤ Δ := (abs_nonneg _).trans (hu ∅ ∅)
        simp only [pairRate, if_neg hij,if_neg hne,normalizedUnseen,unseenCount,Finset.sum_empty,zero_div,
          sub_zero,abs_zero]
        exact div_nonneg (add_nonneg hΔ (by positivity))
          (mul_nonneg (sub_nonneg.mpr hh.le) (sq_nonneg _))
