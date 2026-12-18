import EndoRaysAssembly
noncomputable section
namespace EndoJordan
open Set

namespace WalkPiece
variable {D : ℝ} {q n : ℕ} {A : Bool}
def curve (P : WalkPiece D q n A) (b : Bool) : ℝ→Plane := if b then P.right else P.left

theorem curveC (P : WalkPiece D q n A) (b : Bool) : ContinuousOn (P.curve b) (Icc 0 1) := by
  cases b
  · exact P.leftC
  · exact P.rightC

theorem curveI (P : WalkPiece D q n A) (b : Bool) : InjOn (P.curve b) (Icc 0 1) := by
  cases b
  · exact P.leftI
  · exact P.rightI

theorem curveInTrace (P : WalkPiece D q n A) (b : Bool) (t : ℝ) (ht : t∈Icc 0 1) :
    P.curve b t∈blockTrace D q n A := by
  rw [← P.image]
  cases b
  · exact Or.inl (mem_image_of_mem _ ht)
  · exact Or.inr (mem_image_of_mem _ ht)

theorem curveInBlock (P : WalkPiece D q n A) (b : Bool) (t : ℝ) (ht : t∈Icc 0 1) :
    P.curve b t∈assembledBlock D q n A :=
  (assembledBlock_isClosed _ _ _ _).closure_eq ▸ frontier_subset_closure (P.curveInTrace b t ht).1

theorem curveEndpoints_port (P : WalkPiece D q n A) (z : Plane)
    (h : z=portalLow D q n ∨ z=portalHigh D q n) :
    z=P.curve false 1 ∨ z=P.curve true 1 := by
  rcases P.endpoint with ⟨hl,hr⟩|⟨hl,hr⟩
  · exact h.imp (fun h => h.trans hl.symm) (fun h => h.trans hr.symm)
  · exact h.symm.imp (fun h => h.trans hl.symm) (fun h => h.trans hr.symm)

theorem hitOtherCurve (P : WalkPiece D q n A) (b : Bool) {t s : ℝ}
    (ht : t∈Icc 0 1) (hs : s∈Icc 0 1) (h : P.curve b t=P.curve (!b) s) :
    n=0 ∧ t=0 ∧ s=0 := by
  have hL (e : P.left t=P.right s) : n=0 ∧ t=0 ∧ s=0 := by
    by_cases hn : n=0
    · have H := P.split
      rw [if_pos hn] at H
      have H' : P.left t ∈ P.left '' Icc 0 1 ∩ P.right '' Icc 0 1 :=
        ⟨mem_image_of_mem _ ht,⟨s,hs,e.symm⟩⟩
      have ep : P.left t=P.left 0 := H.1 H'
      exact ⟨hn,P.leftI ht (by norm_num) ep,
        P.rightI hs (by norm_num) (e.symm.trans (ep.trans H.2))⟩
    · have H := P.split
      rw [if_neg hn] at H
      exact (disjoint_left.mp H (mem_image_of_mem P.left ht) ⟨s,hs,e.symm⟩).elim
  cases b
  · exact hL h
  · by_cases hn : n=0
    · have Q := P.split
      rw [if_pos hn] at Q
      have e : P.right t=P.left s := h
      have H' : P.left s ∈ P.left '' Icc 0 1 ∩ P.right '' Icc 0 1 :=
        ⟨mem_image_of_mem _ hs,⟨t,ht,e⟩⟩
      have ep : P.left s=P.left 0 := Q.1 H'
      exact ⟨hn,P.rightI ht (by norm_num) (e.trans (ep.trans Q.2)),
        P.leftI hs (by norm_num) ep⟩
    · have Q := P.split
      rw [if_neg hn] at Q
      have e : P.right t=P.left s := h
      exact (disjoint_left.mp Q (mem_image_of_mem P.left hs) ⟨t,ht,e⟩).elim
end WalkPiece

theorem adjacent_trace_intersection {D : ℝ} (hD : 0<D) (q n : ℕ) (A B : Bool)
    {z : Plane} (h : z∈blockTrace D q n A) (h' : z∈blockTrace D q (n+1) B) :
    z=portalLow D q n ∨ z=portalHigh D q n := by
  have hk : z∈assembledBlock D q n A :=
    (assembledBlock_isClosed _ _ _ _).closure_eq ▸ frontier_subset_closure h.1
  have hl : z∈assembledBlock D q (n+1) B :=
    (assembledBlock_isClosed _ _ _ _).closure_eq ▸ frontier_subset_closure h'.1
  have hC : z∈closedPort D q n := block_contact hD q n A B ▸ ⟨hk,hl⟩
  by_contra H
  have hO : z∈openPort D q n := (portalSpan_end_open D q n) ▸ ⟨hC,by simpa using H⟩
  exact h.2 (Or.inl hO)

theorem adj_piece_curve_collision {D : ℝ} (hD : 0<D) (q n : ℕ) (A : ℕ→Bool) (b c : Bool)
    {t s : ℝ} (ht : t∈Icc 0 1) (hs : s∈Icc 0 1)
    (e : (buildAllPieces hD q A n).curve b t=(buildAllPieces hD q A (n+1)).curve c s) :
    b=c ∧ t=1 ∧ s=0 := by
  let P := buildAllPieces hD q A n
  let Q := buildAllPieces hD q A (n+1)
  have hj (b : Bool) : Q.curve b 0=P.curve b 1 := by
    cases b
    · exact (buildAllPieces_joint hD q A n).1
    · exact (buildAllPieces_joint hD q A n).2
  change P.curve b t=Q.curve c s at e
  have h := adjacent_trace_intersection hD q n (A n) (A (n+1))
    (P.curveInTrace b t ht) (e.symm ▸ Q.curveInTrace c s hs)
  have H := P.curveEndpoints_port (P.curve b t) h
  have hb : P.curve b t=P.curve b 1 := by
    cases b
    · rcases H with h|h
      · exact h
      · have I := P.hitOtherCurve false ht (show (1:ℝ)∈Icc 0 1 by norm_num) h
        norm_num at I
    · rcases H with h|h
      · have I := P.hitOtherCurve true ht (show (1:ℝ)∈Icc 0 1 by norm_num) h
        norm_num at I
      · exact h
  have hT := P.curveI b ht (show (1:ℝ)∈Icc 0 1 by norm_num) hb
  have E : Q.curve c s=Q.curve b 0 := e.symm.trans (hb.trans (hj b).symm)
  have Hbc : b=c := by
    by_contra H
    have H' : b= !c := by cases b <;> cases c <;> simp_all
    rw [H'] at E
    have hFalse := Q.hitOtherCurve c hs (show (0:ℝ)∈Icc 0 1 by norm_num) E
    omega
  subst c
  exact ⟨rfl,hT,Q.curveI b hs (by norm_num) E⟩

#print axioms adj_piece_curve_collision
end EndoJordan
