import CDPlaneQuantifiedActual

open Set
open scoped BigOperators
noncomputable section
namespace ChenDokovic

theorem qPlane_no_single_basic_closed :
    ¬∃ (N : ℕ) (p : Fin N→MvPolynomial (Fin 2) ℝ),∀ a b,
      qPlaneState24 a b∈multiSeparableCone24 (fun _ : Fin 3=>Bool) ↔
      ∀ j,0≤MvPolynomial.eval ![a,b] (p j) := by
  rintro ⟨N,p,h⟩
  have hT : ∀ a b, |a|<1 → |b|<1 → qPlaneState24 a b∈multiSeparableCone24 (fun _ : Fin 3=>Bool) →
      ∀ j,0≤MvPolynomial.eval ![a,b] (p j) := by
    intro a b _ _ ha
    exact (h a b).mp ha
  obtain ⟨E,_,hOut⟩ := qPlane_actual_quantified_arc p hT
  obtain ⟨u,hu,hE⟩ := (Set.Ioo_infinite qCrossCenter_interval24.2).exists_notMem_finset E
  obtain ⟨d,hd,hD⟩ := hOut u hu hE
  have hHalf : d/2∈Ioo (0:ℝ) d := ⟨by linarith,by linarith⟩
  have h' := hD (d/2) hHalf
  exact h'.2.2.2.2.1 ((h _ _).mpr h'.2.2.2.2.2)

theorem qPlane_minimum_two_basic_pieces :
    (∀ a b, qPlaneState24 a b∈multiSeparableCone24 (fun _ : Fin 3=>Bool) ↔
      (2*a^2≤1 ∧ b^2≤1) ∨ b^2≤4*a^2*(1-a^2)) ∧
    ¬∃ (N : ℕ) (p : Fin N→MvPolynomial (Fin 2) ℝ),∀ a b,
      qPlaneState24 a b∈multiSeparableCone24 (fun _ : Fin 3=>Bool) ↔
      ∀ j,0≤MvPolynomial.eval ![a,b] (p j) :=
  ⟨qPlane_two_basic_pieces,qPlane_no_single_basic_closed⟩

#print axioms qPlane_minimum_two_basic_pieces
end ChenDokovic
