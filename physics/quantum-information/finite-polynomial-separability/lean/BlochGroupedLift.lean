import GroupedTensorBridge
import MomentTensorMap

namespace ChenDokovic
open scoped BigOperators

def splitLetter (r : ℕ) (h : r ≤ 4) (w : TensorEntryIndex) :
    (Fin r → EntryIndex) × (Fin (4-r) → EntryIndex) :=
  (fun i => w ((i.castAdd (4-r)).cast (Nat.add_sub_of_le h)),
   fun i => w ((i.natAdd r).cast (Nat.add_sub_of_le h)))

noncomputable def groupedRawEntry (r : ℕ) (h : r ≤ 4) (w : TensorEntryIndex) :
    Matrix (Fin (r+1) × Fin ((4-r)+1)) (Fin (r+1) × Fin ((4-r)+1)) ℂ →ₗ[ℝ] ℂ where
  toFun D :=
    let p := splitLetter r h w
    D (groupedBitIndex r (Prod.fst ∘ p.1) (Prod.fst ∘ p.2))
      (groupedBitIndex r (Prod.snd ∘ p.1) (Prod.snd ∘ p.2)) /
    (splitTensorWeight r (Prod.fst ∘ p.1) (Prod.fst ∘ p.2) *
      (starRingEnd ℂ) (splitTensorWeight r (Prod.snd ∘ p.1) (Prod.snd ∘ p.2)))
  map_add' A B := by simp [Matrix.add_apply,add_div]
  map_smul' s A := by simp [Matrix.smul_apply,Algebra.smul_def,mul_div_assoc]

theorem tensorAtomEntry_split (r : ℕ) (h : r ≤ 4) (w : TensorEntryIndex) (p : BlochPoint) :
    tensorAtomEntry w p =
      (∏ i : Fin r, pauliAtom p.1 p.2.1 p.2.2
         ((splitLetter r h w).1 i).1 ((splitLetter r h w).1 i).2) *
      (∏ i : Fin (4-r), pauliAtom p.1 p.2.1 p.2.2
         ((splitLetter r h w).2 i).1 ((splitLetter r h w).2 i).2) := by
  let f : Fin 4 → ℂ := fun i => pauliAtom p.1 p.2.1 p.2.2 (w i).1 (w i).2
  have H := Fin.prod_univ_add (a:=r) (b:=4-r) (fun i => f (i.cast (Nat.add_sub_of_le h)))
  rw [Fin.prod_congr' f (Nat.add_sub_of_le h)] at H
  exact H

theorem groupedRawEntry_of_bloch (r : ℕ) (h : r ≤ 4) (w : TensorEntryIndex)
    (p : BlochPoint) (a b : ℂ)
    (hp : pauliAtom p.1 p.2.1 p.2.2 = rankOne (fun i : Fin 2 => if i=0 then a else b)) :
    groupedRawEntry r h w (groupedPowerProjector r a b) = tensorAtomEntry w p := by
  simp only [groupedRawEntry,LinearMap.coe_mk,AddHom.coe_mk,grouped_projector_entry_exact]
  rw [tensorAtomEntry_split r h w p,hp]
  simp only [rankOne,Finset.prod_mul_distrib,splitTensorAmplitude,Function.comp_apply,map_mul,map_prod]
  ring

#print axioms groupedRawEntry_of_bloch

theorem grouped_bloch_atom_lifts (r : ℕ) (h : r ≤ 4) (p : BlochPoint)
    (hs : p.1^2 + p.2.1^2 + p.2.2^2 = 1) :
    ∃ a b : ℂ, Complex.normSq a + Complex.normSq b = 1 ∧
      ∀ w : TensorEntryIndex,
        groupedRawEntry r h w (groupedPowerProjector r a b) = tensorAtomEntry w p := by
  obtain ⟨v,hv,hp⟩ := pauliAtom_is_unit_projector p.1 p.2.1 p.2.2 hs
  have he : (fun i : Fin 2 => if i=0 then v 0 else v 1) = v := by
    funext i
    fin_cases i <;> simp
  refine ⟨v 0,v 1,(unitVector_pair (v 0) (v 1)).mp (he.symm ▸ hv),?_⟩
  intro w
  exact groupedRawEntry_of_bloch r h w p (v 0) (v 1) (by rwa [he])

#print axioms grouped_bloch_atom_lifts
end ChenDokovic
