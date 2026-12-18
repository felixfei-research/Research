import BoseShuffleMeasure

open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace BoseTransfer
set_option maxHeartbeats 800000

def leftIndex (m n : ℕ) (p : Equiv.Perm (Fin (m+n))) (i : Fin m) : Fin (m+n) :=
  p.symm (finSumFinEquiv (.inl i : Fin m ⊕ Fin n))
def rightIndex (m n : ℕ) (p : Equiv.Perm (Fin (m+n))) (i : Fin n) : Fin (m+n) :=
  p.symm (finSumFinEquiv (.inr i : Fin m ⊕ Fin n))
def validShuffle (m n : ℕ) (p : Equiv.Perm (Fin (m+n))) : Prop :=
  StrictMono (leftIndex m n p) ∧ StrictMono (rightIndex m n p)

theorem side_order_iff (s t : MarkShape) (p : Equiv.Perm (Fin (s.1+t.1)))
    (x : Times s.1 × Times t.1) (T : ℝ)
    (hx : mergeTimeEquiv s.1 t.1 x ∈ shuffleChamber p T) :
    x ∈ timeSimplex s.1 T ×ˢ timeSimplex t.1 T ↔ validShuffle s.1 t.1 p := by
  let y := mergeTimeEquiv s.1 t.1 x ∘ p
  have hy : y ∈ timeSimplex (s.1+t.1) T := hx
  have hmerge : mergeTimeEquiv s.1 t.1 x =
      joinTimes (⟨s,x.1⟩ : BondHistory) (⟨t,x.2⟩ : BondHistory) := (join_eq_merge (⟨s,x.1⟩ : BondHistory) (⟨t,x.2⟩ : BondHistory)).symm
  have hl : x.1 = y ∘ leftIndex s.1 t.1 p := by
    funext i
    simp [y, leftIndex, hmerge, joinTimes]
  have hr : x.2 = y ∘ rightIndex s.1 t.1 p := by
    funext i
    simp [y, rightIndex,hmerge,joinTimes]
  constructor
  · rintro ⟨h1,h2⟩
    rw [hl] at h1
    rw [hr] at h2
    exact ⟨fun i j h => hy.1.lt_iff_lt.mp (h1.1 h),fun i j h => hy.1.lt_iff_lt.mp (h2.1 h)⟩
  · rintro ⟨h1,h2⟩
    apply Set.mem_prod.mpr
    rw [hl,hr]
    exact ⟨⟨hy.1.comp h1,fun i => hy.2 _⟩,⟨hy.1.comp h2,fun i => hy.2 _⟩⟩

end BoseTransfer
