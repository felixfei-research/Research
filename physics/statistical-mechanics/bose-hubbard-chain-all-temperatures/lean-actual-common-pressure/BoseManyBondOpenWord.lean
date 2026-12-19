import BoseManyBondCycleWord

open scoped BigOperators
noncomputable section
namespace BoseTransfer
open Classical

def emptyBoseBondHistory : BondHistory := ⟨⟨0,Fin.elim0⟩,Fin.elim0⟩

def closeOpenHistories {L : ℕ} (H : Fin (L-1) → BondHistory) : Fin L → BondHistory :=
  fun e => if he : e.val < L-1 then H ⟨e.val,he⟩ else emptyBoseBondHistory

def openEventIntoCycle {L : ℕ} (H : Fin (L-1) → BondHistory) :
    (Σ e, Fin (H e).1.1) → Σ e, Fin (closeOpenHistories H e).1.1
  | ⟨e,i⟩ => ⟨BoseWinding.left e, ⟨i.val, by
      simpa [closeOpenHistories,BoseWinding.left,e.isLt] using i.isLt⟩⟩

def openCycleEventEquiv {L : ℕ} (H : Fin (L-1) → BondHistory) :
    (Σ e, Fin (H e).1.1) ≃ Σ e, Fin (closeOpenHistories H e).1.1 :=
  Equiv.ofBijective (openEventIntoCycle H) (by
    constructor
    · rintro ⟨e,i⟩ ⟨f,j⟩ he
      have hi : e = f := by
        apply Fin.ext
        exact congrArg (fun a => a.1.val) he
      subst f
      have hh : i.val = j.val := congrArg (fun a => a.2.val) he
      have ij := Fin.ext hh
      cases ij
      rfl
    · rintro ⟨e,i⟩
      by_cases he : e.val < L-1
      · let f : Fin (L-1) := ⟨e.val,he⟩
        have hj : i.val < (H f).1.1 := by
          simpa [closeOpenHistories,he,f] using i.isLt
        refine ⟨⟨f,⟨i.val,hj⟩⟩,?_⟩
        have hfe : BoseWinding.left f = e := Fin.ext rfl
        apply Sigma.ext hfe
        apply heq_of_eq
        exact Fin.ext rfl
      · have hz : i.val < 0 := by simpa [closeOpenHistories,he,emptyBoseBondHistory] using i.isLt
        omega)

theorem open_mark_is_cycle_nonwrap {L Q : ℕ} (hL : 3 ≤ L) (β J : ℝ) (e : Fin (L-1)) (b : Bool) :
    actualLatticeOpenMark (Q:=Q) β J (e,b) =
      actualLatticeCycleMark (by omega : 0 < L) β J (BoseWinding.left e,b) := by
  have he : actualCyclicNeighbor L (by omega) (BoseWinding.left e) = BoseWinding.right e := by
    apply Fin.ext
    change (e.val+1)%L = e.val+1
    exact Nat.mod_eq_of_lt (by omega)
  simp [actualLatticeOpenMark,actualLatticeCycleMark,he]

theorem open_extend_indexed_eq {L n : ℕ} (H : Fin (L-1) → BondHistory)
    (g : (Σ e, Fin (H e).1.1) ≃ Fin n) (k : Fin n) :
    let e := indexedPhysicalEvents H g k
    indexedPhysicalEvents (closeOpenHistories H) ((openCycleEventEquiv H).symm.trans g) k =
      ⟨e.time,BoseWinding.left e.edge,e.plus⟩ := by
  obtain ⟨⟨a,i⟩,rfl⟩ := g.surjective k
  dsimp only
  rw [indexedPhysicalEvents_at]
  let c := openCycleEventEquiv H
  have he : ((c.symm.trans g).symm (g ⟨a,i⟩)) = c ⟨a,i⟩ := by
    change c (g.symm (g ⟨a,i⟩)) = c ⟨a,i⟩
    exact congrArg c (g.symm_apply_apply _)
  unfold indexedPhysicalEvents
  dsimp only
  rw [he]
  have hh : i.val < (closeOpenHistories H (BoseWinding.left a)).1.1 :=
    (openEventIntoCycle H ⟨a,i⟩).2.isLt
  change (⟨(closeOpenHistories H (BoseWinding.left a)).2 ⟨i.val,_⟩,
     BoseWinding.left a, (closeOpenHistories H (BoseWinding.left a)).1.2 ⟨i.val,_⟩⟩ :
       LatticeEvent (Fin L)) = _
  have hB : closeOpenHistories H (BoseWinding.left a) = H a := by
    unfold closeOpenHistories
    split
    · congr 1
    · rename_i hn; exact (hn a.isLt).elim
  have hJ : (⟨closeOpenHistories H (BoseWinding.left a), ⟨i.val, hh⟩⟩ : Σ b : BondHistory, Fin b.1.1) =
      ⟨H a,i⟩ := by
    apply Sigma.ext hB
    exact (Fin.heq_ext_iff (congrArg (fun b : BondHistory => b.1.1) hB)).mpr rfl
  exact congrArg (fun z : Σ b : BondHistory, Fin b.1.1 =>
    (⟨z.1.2 z.2,BoseWinding.left a,z.1.1.2 z.2⟩ : LatticeEvent (Fin L))) hJ

theorem edgeMarkedTimeWord_map_labels {ι κ ξ : Type*} [Fintype ξ] [DecidableEq ξ]
    (A : Mat ξ) (F : κ → Mat ξ) (c : ι → κ)
    (n : ℕ) (T : ℝ) (z : Times n) (d : Fin n → ι) :
    edgeMarkedTimeWord A (F ∘ c) n T z d = edgeMarkedTimeWord A F n T z (c ∘ d) := by
  induction n generalizing T with
  | zero => rfl
  | succ n ih =>
    rw [edgeMarkedTimeWord,edgeMarkedTimeWord,ih]
    rfl

theorem open_marked_trace_bondKernels {L n Q : ℕ} (hL : 3 ≤ L)
    (β U μ J : ℝ) (hβJ : 0 ≤ β*J)
    (H : Fin (L-1) → BondHistory) (g : (Σ e, Fin (H e).1.1) ≃ Fin n)
    (hs : StrictMono fun k => (indexedPhysicalEvents H g k).time) :
    (edgeMarkedTimeWord ((-β) • (BoseWinding.onsite U μ : LatticeMatrix L Q))
      (actualLatticeOpenMark β J) n 1
      (fun k => (indexedPhysicalEvents H g k).time)
      (fun k => ((indexedPhysicalEvents H g k).edge,(indexedPhysicalEvents H g k).plus))).trace =
       ∏ x, bondKernel Q β U μ J
          (closeOpenHistories H ((cycleNeighborEquiv (by omega : 0 < L)).symm x))
          (closeOpenHistories H x) := by
  let c := fun d : Fin (L-1) × Bool => (BoseWinding.left d.1,d.2)
  have he : actualLatticeOpenMark (Q:=Q) (L:=L) β J =
      actualLatticeCycleMark (by omega : 0 < L) β J ∘ c := by
    funext d
    exact open_mark_is_cycle_nonwrap hL β J d.1 d.2
  rw [he,edgeMarkedTimeWord_map_labels]
  have hw := cycle_marked_trace_bondKernels (Q:=Q) hL β U μ J hβJ (closeOpenHistories H)
    ((openCycleEventEquiv H).symm.trans g)
    (by simpa only [open_extend_indexed_eq] using hs)
  simpa only [open_extend_indexed_eq, Function.comp_apply, c] using hw

#print axioms open_marked_trace_bondKernels
#print axioms openCycleEventEquiv
end BoseTransfer
