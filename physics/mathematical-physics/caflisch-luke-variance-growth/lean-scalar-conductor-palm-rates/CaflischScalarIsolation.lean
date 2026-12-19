import CaflischScalarMark
open Set
namespace CaflischScalar

variable {X : Type*}

def GreedyAccepts (prior : X → X → Prop) (P A : Set X) : Prop :=
  ∀ x, x∈A ↔ x∈P ∧ ∀ y, prior y x → y∉A

/-- Neighbor-free marked proposal is accepted, and every other acceptance
is unchanged. The exact one-bit add/remove assertion needs no quantitative
resampling theorem and applies to the well-founded predecessor model. -/
theorem isolated_mark_exact_insertion {prior : X → X → Prop}
    (hWF : WellFounded prior) {P A A' : Set X} {z : X}
    (hz : z∉P)
    (hIsoLeft : ∀ y∈P, ¬prior y z)
    (hIsoRight : ∀ y∈P, ¬prior z y)
    (hA : GreedyAccepts prior P A) (hA' : GreedyAccepts prior (insert z P) A') :
    A'=insert z A := by
  have hOutside : ∀ y∉P, y∉A := fun y hy hya => hy ((hA y).mp hya).1
  have hz' : z∈A' := by
    apply (hA' z).mpr
    refine ⟨mem_insert z P,?_⟩
    intro y hy hya
    have hyp := ((hA' y).mp hya).1
    rcases (mem_insert_iff.mp hyp) with rfl|hp
    · exact (hWF.isIrrefl.irrefl _) hy
    · exact hIsoLeft y hp hy
  have hEq : ∀ x, x≠z → (x∈A' ↔ x∈A) := by
    intro x
    induction x using hWF.induction with
    | h x IH =>
      intro hne
      have hh : x∈insert z P ↔ x∈P := by simp [hne]
      rw [hA' x,hA x,hh]
      constructor
      · rintro ⟨hp,ha⟩
        refine ⟨hp,fun y hy hya=>?_⟩
        have hyne : y≠z := fun he=>hz (he ▸ (hA y).mp hya |>.1)
        exact ha y hy ((IH y hy hyne).mpr hya)
      · rintro ⟨hp,ha⟩
        refine ⟨hp,fun y hy hya=>?_⟩
        have hyne : y≠z := fun he=>hIsoRight x hp (he ▸ hy)
        exact ha y hy ((IH y hy hyne).mp hya)
  ext x
  by_cases h : x=z
  · subst x
    exact iff_of_true hz' (mem_insert z A)
  · exact (hEq x h).trans (by simp [h])

end CaflischScalar
