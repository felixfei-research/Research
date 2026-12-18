import NashConditional
import Mathlib.Logic.Equiv.Fin.Basic

namespace NishimoriOrder

abbrev LexEdge (b l : ℕ) := {p : (Fin b × Fin l) × (Fin b × Fin l) //
  p.1.1 < p.2.1 ∨ (p.1.1 = p.2.1 ∧ p.1.2 < p.2.2)}
abbrev LocalEdge (l : ℕ) := {p : Fin l × Fin l // p.1 < p.2}
abbrev SplitEdge (b l : ℕ) := (Fin b × LocalEdge l) ⊕ (LocalEdge b × (Fin l × Fin l))

/-- One coordinate per edge, either internal to exactly one child or crossing exactly one ordered pair of children. -/
def splitLexEdge (b l : ℕ) : LexEdge b l ≃ SplitEdge b l where
  toFun x := if h : x.val.1.1 < x.val.2.1 then
    Sum.inr (⟨(x.val.1.1,x.val.2.1),h⟩,(x.val.1.2,x.val.2.2))
    else Sum.inl (x.val.1.1,⟨(x.val.1.2,x.val.2.2),(x.property.resolve_left h).2⟩)
  invFun
    | .inl (i, e) => ⟨((i,e.val.1),(i,e.val.2)), Or.inr ⟨rfl,e.property⟩⟩
    | .inr (e, (x,y)) => ⟨((e.val.1,x),(e.val.2,y)), Or.inl e.property⟩
  left_inv x := by
    by_cases h : x.val.1.1 < x.val.2.1
    · simp only [dif_pos h]
    · have he := (x.property.resolve_left h).1
      simp only [dif_neg h]
      apply Subtype.ext
      exact Prod.ext rfl (Prod.ext he rfl)
  right_inv x := by
    rcases x with ⟨i,e⟩ | ⟨e,x,y⟩
    · simp
    · simp [e.property]

theorem block_flat_lt {b l : ℕ} (p q : Fin b × Fin l) :
    finProdFinEquiv p < finProdFinEquiv q ↔ p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2) := by
  change p.2.val + l * p.1.val < q.2.val + l * q.1.val ↔ _
  rw [← Fin.val_fin_lt, ← Fin.val_fin_lt, Fin.ext_iff]
  have hp := p.2.isLt
  have hq := q.2.isLt
  constructor
  · intro hx
    rcases lt_trichotomy p.1.val q.1.val with h|h|h
    · exact Or.inl h
    · exact Or.inr ⟨h, by simpa [h] using hx⟩
    · have hs := Nat.mul_le_mul_left l (Nat.succ_le_of_lt h)
      rw [Nat.mul_succ] at hs
      omega
  · rintro (h|⟨h,hy⟩)
    · have hs := Nat.mul_le_mul_left l (Nat.succ_le_of_lt h)
      rw [Nat.mul_succ] at hs
      omega
    · simpa [h] using hy

def splitActualEdges (b l : ℕ) : LocalEdge (b*l) ≃ SplitEdge b l :=
  (Equiv.subtypeEquiv (Equiv.prodCongr finProdFinEquiv.symm finProdFinEquiv.symm) (by
    intro p
    simpa only [Equiv.apply_symm_apply] using (block_flat_lt (finProdFinEquiv.symm p.1) (finProdFinEquiv.symm p.2)))).trans
    (splitLexEdge b l)

#print axioms splitActualEdges
end NishimoriOrder
