import BoseShuffleOrder
import Mathlib.Data.Finset.Sort

open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace BoseTransfer
set_option maxHeartbeats 1200000

def inLeft {m n : ℕ} (p : Equiv.Perm (Fin (m+n))) (i : Fin (m+n)) : Bool :=
  match (finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m+n)).symm (p i) with
  | .inl _ => true
  | .inr _ => false

theorem inLeft_iff_range {m n : ℕ} (p : Equiv.Perm (Fin (m+n))) (i : Fin (m+n)) :
    inLeft p i = true ↔ i ∈ range (leftIndex m n p) := by
  constructor
  · intro hi
    unfold inLeft at hi
    rcases h : (finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m+n)).symm (p i) with j | j
    · refine ⟨j,?_⟩
      unfold leftIndex
      calc
        p.symm (finSumFinEquiv (.inl j : Fin m ⊕ Fin n)) =
          p.symm (finSumFinEquiv (finSumFinEquiv.symm (p i))) := by rw [h]
        _ = i := by simp
    · rw [h] at hi
      contradiction
  · rintro ⟨j,rfl⟩
    simp [inLeft,leftIndex]

theorem inRight_iff_range {m n : ℕ} (p : Equiv.Perm (Fin (m+n))) (i : Fin (m+n)) :
    inLeft p i = false ↔ i ∈ range (rightIndex m n p) := by
  constructor
  · intro hi
    unfold inLeft at hi
    rcases h : (finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m+n)).symm (p i) with j | j
    · rw [h] at hi
      contradiction
    · refine ⟨j,?_⟩
      unfold rightIndex
      calc
        p.symm (finSumFinEquiv (.inr j : Fin m ⊕ Fin n)) =
          p.symm (finSumFinEquiv (finSumFinEquiv.symm (p i))) := by rw [h]
        _ = i := by simp
  · rintro ⟨j,rfl⟩
    simp [inLeft,rightIndex]

theorem mono_fin_range_unique {m : ℕ} {α : Type*} [LinearOrder α] {f g : Fin m → α}
    (hf : StrictMono f) (hg : StrictMono g) (h : range f = range g) : f = g := by
  let eq : Fin m ≃ Fin m := (Equiv.ofInjective f hf.injective).trans
    ((Equiv.setCongr h).trans (Equiv.ofInjective g hg.injective).symm)
  have he (i : Fin m) : g (eq i) = f i := by
    change ((Equiv.ofInjective g hg.injective) (eq i)).val = f i
    unfold eq
    simp only [Equiv.trans_apply,Equiv.apply_symm_apply]
    rfl
  have hh : g ∘ eq = g ∘ (Equiv.refl (Fin m)) :=
    Tuple.unique_monotone (show Monotone (g ∘ eq) from by
      intro i j hij; simpa only [Function.comp_apply,he] using hf.monotone hij) hg.monotone
  funext i
  exact (he i).symm.trans (congrFun hh i)

theorem shuffle_encoding_injective {m n : ℕ} {p q : Equiv.Perm (Fin (m+n))}
    (hp : validShuffle m n p) (hq : validShuffle m n q) (h : inLeft p = inLeft q) : p = q := by
  have h1 : leftIndex m n p = leftIndex m n q :=
    mono_fin_range_unique hp.1 hq.1 (by ext i; rw [←inLeft_iff_range,←inLeft_iff_range,h])
  have h2 : rightIndex m n p = rightIndex m n q :=
    mono_fin_range_unique hp.2 hq.2 (by ext i; rw [←inRight_iff_range,←inRight_iff_range,h])
  suffices H : p.symm = q.symm by simpa using congrArg Equiv.symm H
  ext i
  let e : Fin m ⊕ Fin n ≃ Fin (m+n) := finSumFinEquiv
  obtain ⟨z,rfl⟩ := e.surjective i
  cases z with
  | inl j => exact congrArg Fin.val (congrFun h1 j)
  | inr j => exact congrArg Fin.val (congrFun h2 j)

end BoseTransfer
