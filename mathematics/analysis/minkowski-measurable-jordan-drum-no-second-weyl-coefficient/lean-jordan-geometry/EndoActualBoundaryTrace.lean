import EndoBlockPorts
noncomputable section
namespace EndoJordan
open Set Filter Metric
open scoped Topology BigOperators
open Classical

def blockTrace (D : ℝ) (q n : ℕ) (A : Bool) : Set Plane :=
  frontier (assembledBlock D q n A) \ (openPort D q n ∪ if n=0 then ∅ else openPort D q (n-1))

theorem strict_block_before_tip {D : ℝ} (hD : 1<D) (hD₂ : D<2) (q : ℕ)
    (hq : (D-1)/(2-D)<(q:ℝ)) (n : ℕ) :
    originX D q (n+1)<totalSpan D q := by
  have H := (origin_strictMono D q) (show n+1<n+2 by omega)
  rcases block_span_bounded hD hD₂ q hq (n+1) with ⟨_,h⟩
  rw [← origin_succ] at h
  exact H.trans_le h

theorem tip_not_block {D : ℝ} (hD : 1<D) (hD₂ : D<2) (q : ℕ)
    (hq : (D-1)/(2-D)<(q:ℝ)) (n : ℕ) (A : Bool) :
    terminalPoint D q ∉assembledBlock D q n A := by
  intro h
  exact (strict_block_before_tip hD hD₂ q hq n).not_ge (block_x_interval (by linarith : 0<D) q n A h).1.2

theorem actual_tip_boundary {D : ℝ} (hD : 1<D) (hD₂ : D<2) (q : ℕ)
    (hq : (D-1)/(2-D)<(q:ℝ)) (A : ℕ→Bool) :
    terminalPoint D q∈frontier (assembledDomain D q A) := by
  rw [actual_boundary_eq_removed_interior hD hD₂ q hq A]
  refine ⟨Or.inl rfl,?_⟩
  have H : assembledClosed D q A⊆Iic (totalSpan D q)×ˢ (univ:Set ℝ) := by
    rintro z (h|h)
    · change z=terminalPoint D q at h
      subst z
      exact ⟨(le_rfl : totalSpan D q≤totalSpan D q),mem_univ _⟩
    · obtain ⟨n,hn⟩ := mem_iUnion.mp h
      exact ⟨(block_x_interval (by linarith : 0<D) q n (A n) hn).1.2.trans
        (strict_block_before_tip hD hD₂ q hq n).le,mem_univ _⟩
  intro h
  have h' := interior_mono H h
  simp only [interior_prod_eq,interior_Iic,interior_univ,mem_prod,mem_Iio,mem_univ,and_true] at h'
  exact (lt_irrefl (totalSpan D q)) h'

def removedBlocks (D : ℝ) (q : ℕ) (A : ℕ→Bool) (S : Set ℕ) : Set Plane :=
  {terminalPoint D q} ∪ ⋃ n, if n∈S then ∅ else assembledBlock D q n (A n)

theorem removedBlocks_closed {D : ℝ} (hD : 1<D) (hD₂ : D<2) (q : ℕ)
    (hq : (D-1)/(2-D)<(q:ℝ)) (A : ℕ→Bool) (S : Set ℕ) :
    IsClosed (removedBlocks D q A S) := by
  apply closed_union_with_tail _ _
  · intro n
    split_ifs
    · exact isClosed_empty
    · exact assembledBlock_isClosed _ _ _ _
  · intro r hr
    refine (assembled_tails_in_ball hD hD₂ q hq A r hr).mono (fun n hn => ?_)
    split_ifs
    · exact empty_subset _
    · exact hn

theorem split_body_at_blocks (D : ℝ) (q : ℕ) (A : ℕ→Bool) (S : Set ℕ) :
    assembledClosed D q A = (⋃ n∈S, assembledBlock D q n (A n)) ∪ removedBlocks D q A S := by
  ext z
  simp only [assembledClosed,removedBlocks,terminalPoint,mem_union,mem_iUnion]
  constructor
  · rintro (h|⟨n,hn⟩)
    · exact Or.inr (Or.inl h)
    · by_cases H : n∈S
      · exact Or.inl ⟨n,H,hn⟩
      · exact Or.inr (Or.inr ⟨n,by simpa [H]⟩)
  · rintro (⟨n,_,hn⟩|h|⟨n,hn⟩)
    · exact Or.inr ⟨n,hn⟩
    · exact Or.inl h
    · by_cases H : n∈S
      · simp [H] at hn
      · exact Or.inr ⟨n,by simpa [H] using hn⟩

theorem actual_interior_on_only_blocks {D : ℝ} (hD : 1<D) (hD₂ : D<2) (q : ℕ)
    (hq : (D-1)/(2-D)<(q:ℝ)) (A : ℕ→Bool) (S : Set ℕ) {z : Plane}
    (hz : z≠terminalPoint D q) (hS : ∀ n, z∈assembledBlock D q n (A n) → n∈S)
    (hU : z∈assembledDomain D q A) :
    z∈interior (⋃ n∈S, assembledBlock D q n (A n)) := by
  have H : z∉removedBlocks D q A S := by
    rintro (h|h)
    · exact hz h
    · obtain ⟨n,hn⟩ := mem_iUnion.mp h
      by_cases hs : n∈S
      · simpa [hs] using hn
      · exact hs (hS _ (by simpa [hs] using hn))
  have h := hU
  unfold assembledDomain at h
  rw [split_body_at_blocks D q A S] at h
  exact interior_union_outside_other (removedBlocks_closed hD hD₂ q hq A S) H h

theorem actual_frontier_traces {D : ℝ} (hD : 1<D) (hD₂ : D<2) (q : ℕ)
    (hq : (D-1)/(2-D)<(q:ℝ)) (A : ℕ→Bool) :
    frontier (assembledDomain D q A) = {terminalPoint D q}∪⋃ n,blockTrace D q n (A n) := by
  have hP : 0<D := by linarith
  ext z
  constructor
  · intro hz
    rw [actual_boundary_eq_removed_interior hD hD₂ q hq A] at hz
    rcases hz.1 with ht|ht
    · exact Or.inl ht
    · obtain ⟨n,hn⟩ := mem_iUnion.mp ht
      right
      refine mem_iUnion.mpr ⟨n,?_⟩
      have hF : z∈frontier (assembledBlock D q n (A n)) := by
        rw [(assembledBlock_isClosed _ _ _ _).frontier_eq]
        exact ⟨hn,fun h => hz.2 (interior_mono (fun p hp =>
          Or.inr (mem_iUnion.mpr ⟨n,hp⟩)) h)⟩
      refine ⟨hF,?_⟩
      rintro (hOut|hIn)
      · exact hz.2 (interior_mono (fun p hp => Or.inr (hp.elim
          (fun h => mem_iUnion.mpr ⟨n,h⟩) (fun h => mem_iUnion.mpr ⟨n+1,h⟩)))
          (block_open_port hP q n (A n) (A (n+1)) hOut))
      · rcases n with _|n
        · simpa using hIn
        · have hIn' : z∈openPort D q n := by simpa using hIn
          exact hz.2 (interior_mono (fun p hp => Or.inr (hp.elim
            (fun h => mem_iUnion.mpr ⟨n,h⟩) (fun h => mem_iUnion.mpr ⟨n+1,h⟩)))
            (block_open_port hP q n (A n) (A (n+1)) hIn'))
  · rintro (hz|hz)
    · change z=terminalPoint D q at hz
      subst z
      exact actual_tip_boundary hD hD₂ q hq A
    · obtain ⟨n,hn⟩ := mem_iUnion.mp hz
      have hzn : z∈assembledBlock D q n (A n) :=
        (assembledBlock_isClosed _ _ _ _).closure_eq ▸ frontier_subset_closure hn.1
      have hzt : z≠terminalPoint D q := fun e => tip_not_block hD hD₂ q hq n (A n) (e ▸ hzn)
      rw [actual_boundary_eq_removed_interior hD hD₂ q hq A]
      refine ⟨Or.inr (mem_iUnion.mpr ⟨n,hzn⟩),?_⟩
      intro hu
      have both_bad (m : ℕ) (hm : z∈assembledBlock D q m (A m))
          (hm' : z∈assembledBlock D q (m+1) (A (m+1))) (hO : z∉openPort D q m) : False := by
        have only (k : ℕ) (hk : z∈assembledBlock D q k (A k)) : k∈({m,m+1}:Set ℕ) := by
          by_contra hnK
          simp only [mem_insert_iff,mem_singleton_iff,not_or] at hnK
          by_cases e : k<m
          · exact disjoint_left.mp (nonconsecutive_blocks_disjoint hP q (show k+1<m+1 by omega) (A k) (A (m+1))) hk hm'
          · exact disjoint_left.mp (nonconsecutive_blocks_disjoint hP q (show m+1<k by omega) (A m) (A k)) hm hk
        have H := actual_interior_on_only_blocks hD hD₂ q hq A _ hzt only hu
        simp only [biUnion_insert,biUnion_singleton] at H
        have Hc : z∈closedPort D q m := block_contact hP q m (A m) (A (m+1)) ▸ ⟨hm,hm'⟩
        have hE : z∈doorEnds (portalX D q m) (portalY D q m) (portalY D q m+interGap D q m) := by
          by_contra H'
          exact hO ((portalSpan_end_open D q m) ▸ ⟨Hc,H'⟩)
        exact block_port_endpoints_external hP q m (A m) (A (m+1)) hE H
      by_cases H : ∃ m, m≠n ∧ z∈assembledBlock D q m (A m)
      · obtain ⟨m,hm,hmZ⟩ := H
        have hl : m≤n+1 := by
          by_contra! H
          exact disjoint_left.mp (nonconsecutive_blocks_disjoint hP q H (A n) (A m)) hzn hmZ
        have hr : n≤m+1 := by
          by_contra! H
          exact disjoint_left.mp (nonconsecutive_blocks_disjoint hP q H (A m) (A n)) hmZ hzn
        have only : m=n+1 ∨ n=m+1 := by omega
        rcases only with e|e
        · subst m
          exact both_bad n hzn hmZ (fun h => hn.2 (Or.inl h))
        · subst n
          exact both_bad m hmZ hzn (fun h => hn.2 (Or.inr (by simpa using h)))
      · have only (m : ℕ) (hm : z∈assembledBlock D q m (A m)) : m∈({n}:Set ℕ) := by
          by_contra h
          exact H ⟨m,h,hm⟩
        have h := actual_interior_on_only_blocks hD hD₂ q hq A _ hzt only hu
        simp only [biUnion_singleton] at h
        exact disjoint_left.mp disjoint_interior_frontier h hn.1

#print axioms actual_frontier_traces
end EndoJordan
