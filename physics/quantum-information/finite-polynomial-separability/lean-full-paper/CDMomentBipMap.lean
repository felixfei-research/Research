import CDBipLarger

open Matrix Set
open scoped Matrix BigOperators ComplexOrder
noncomputable section
namespace CDBipartite

def ActualMomentBipMap (r s : ℕ) : Prop :=
  ∃ E : V25→ₗ[ℝ] Matrix (PairIdx r s) (PairIdx r s) ℂ,
    (∀ m, (E m).IsHermitian ∧ (E m).trace=(m 0:ℂ)) ∧
    (∀ m, E m∈sep r s ↔ m∈moments)

theorem actualMomentBipBase {r s : ℕ} (h : r+s=4)
    (hS : ∀ m,physMatrix h m∈sep r s ↔ m∈moments) : ActualMomentBipMap r s :=
  ⟨physLin h,fun m=>⟨phys_hermitian h m,phys_trace h m⟩,hS⟩

theorem pad_herm_actual {A B : Type*} [Fintype A] [DecidableEq B] (e : A↪B)
    (M : Matrix A A ℂ) (hM : M.IsHermitian) : (pad e M).IsHermitian := by
  change (embeddingMatrix e * M * (embeddingMatrix e).conjTranspose).conjTranspose = _
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hM.eq]
  exact (Matrix.mul_assoc _ _ _).symm

theorem actualMomentBipEmbed {r s R S : ℕ} (e : Fin (r+1)↪Fin (R+1)) (f : Fin (s+1)↪Fin (S+1))
    (h : ActualMomentBipMap r s) : ActualMomentBipMap R S := by
  obtain ⟨E,hE,hsep⟩ := h
  refine ⟨(padLinear (embedPair e f)).comp E,?_,?_⟩
  · intro m
    change (pad (embedPair e f) (E m)).IsHermitian ∧ (pad (embedPair e f) (E m)).trace=(m 0:ℂ)
    exact ⟨pad_herm_actual _ _ (hE m).1,(pad_trace _ _).trans (hE m).2⟩
  · intro m
    change pad (embedPair e f) (E m)∈sep R S ↔ _
    exact (pad_sep_iff e f (E m)).trans (hsep m)

theorem actualMomentBipSwap {r s : ℕ} (h : ActualMomentBipMap r s) : ActualMomentBipMap s r := by
  obtain ⟨E,hE,hsep⟩ := h
  refine ⟨swapFactors.comp E,?_,?_⟩
  · intro m
    refine ⟨(hE m).1.submatrix Prod.swap,?_⟩
    change (∑ i : PairIdx s r, E m i.swap i.swap)=(m 0:ℂ)
    rw [←(hE m).2]
    exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ (fun i=>rfl)
  · intro m
    exact (swap_sep_iff (E m)).trans (hsep m)

theorem all_actualMomentBipMaps (r s : ℕ) (h : 2<r*s) : ActualMomentBipMap r s := by
  have hr : 1≤r := by
    by_contra! H
    have hz : r=0 := by omega
    simp [hz] at h
  have hs : 1≤s := by
    by_contra! H
    have hz : s=0 := by omega
    simp [hz] at h
  by_cases hr1 : r=1
  · subst r
    have H : 3≤s := by simpa using h
    exact actualMomentBipEmbed (Fin.castLEEmb (by omega : 1+1≤1+1))
      (Fin.castLEEmb (by omega : 3+1≤s+1)) (actualMomentBipBase (by decide) sep_one_three_iff)
  · by_cases hs1 : s=1
    · subst s
      have H : 3≤r := by simpa using h
      exact actualMomentBipSwap (actualMomentBipEmbed (Fin.castLEEmb (by omega : 1+1≤1+1))
        (Fin.castLEEmb (by omega : 3+1≤r+1)) (actualMomentBipBase (by decide) sep_one_three_iff))
    · exact actualMomentBipEmbed (Fin.castLEEmb (by omega : 2+1≤r+1))
        (Fin.castLEEmb (by omega : 2+1≤s+1)) (actualMomentBipBase (by decide) sep_two_two_iff)

#print axioms all_actualMomentBipMaps
end CDBipartite
