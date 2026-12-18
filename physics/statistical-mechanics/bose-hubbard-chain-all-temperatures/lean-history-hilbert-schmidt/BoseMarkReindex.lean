import BoseShuffleReindex
import BoseShuffleCounts

open Set MeasureTheory
open scoped ENNReal Matrix Matrix.Norms.Operator
noncomputable section
namespace BoseTransfer
set_option maxHeartbeats 1200000

def markDirection (m n : ℕ) (p : Equiv.Perm (Fin (m+n))) :
    ((Fin m → Bool) × (Fin n → Bool)) ≃ (Fin (m+n) → Bool) :=
  (((Equiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n => Bool)).symm.trans
    (Equiv.piCongrLeft (fun _ : Fin (m+n) => Bool) finSumFinEquiv)).trans
    (Equiv.piCongrLeft (fun _ : Fin (m+n) => Bool) p.symm)).trans
  (Equiv.piCongrRight fun i =>
    if inLeft (m:=m) (n:=n) p i then Equiv.refl Bool else ⟨Bool.not,Bool.not,by intro x; cases x <;> rfl,by intro x; cases x <;> rfl⟩)

theorem markDirection_apply (m n : ℕ) (p : Equiv.Perm (Fin (m+n))) (a : Fin m → Bool)
    (b : Fin n → Bool) (i : Fin (m+n)) :
    markDirection m n p (a,b) i =
    (match (finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m+n)).symm (p i) with
    | .inl j => a j
    | .inr j => !b j) := by
  rw [markDirection,Equiv.trans_apply,Equiv.trans_apply,Equiv.trans_apply]
  simp only [Equiv.piCongrRight_apply,Pi.map_apply]
  rw [Equiv.piCongrLeft_apply_eq_cast]
  simp only [cast_eq,Equiv.symm_symm]
  rw [Equiv.piCongrLeft_apply_eq_cast]
  simp only [cast_eq]
  unfold inLeft
  rcases h : (finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m+n)).symm (p i) with j | j
  · simp [h]
  · simp [h]

theorem paired_reindexed (Q R : ℕ) (β U μ J : ℝ) (s t : MarkShape)
    (p : Equiv.Perm (Fin (s.1+t.1))) (x : Times s.1 × Times t.1) :
    pairWord Q R β U μ J 0 (joinEventsOn ⟨s,x.1⟩ ⟨t,x.2⟩ p) =
      markedTimeWord (pairDiagonalGenerator Q R β U μ)
        (fun d => (β*J) • pairedLadder Q R d) _ 1 (sortingEquiv s t p x)
        (markDirection s.1 t.1 p (s.2,t.2)) := by
  rw [pairWord_abstract,joinEventsOn,abstractEventsWord_ordered]
  congr 1
  · funext i
    have hh := congrFun (sorting_times s t p x) i
    rw [hh]
    change _ = mergeTimeEquiv s.1 t.1 (x.1,x.2) (p i)
    rw [← join_eq_merge (⟨s,x.1⟩ : BondHistory) (⟨t,x.2⟩ : BondHistory)]
    unfold joinTimes
    simp only [Function.comp_apply]
    rcases h : (finSumFinEquiv : Fin s.1 ⊕ Fin t.1 ≃ Fin (s.1+t.1)).symm (p i) with j | j <;>
      simp only [h, Sum.elim_inl,Sum.elim_inr]
  · funext i
    rw [markDirection_apply]
    rcases h : (finSumFinEquiv : Fin s.1 ⊕ Fin t.1 ≃ Fin (s.1+t.1)).symm (p i) with j | j
    · cases h' : s.2 j <;> simp [Event.up,h']
    · cases h' : t.2 j <;> simp [Event.up,h']

end BoseTransfer
