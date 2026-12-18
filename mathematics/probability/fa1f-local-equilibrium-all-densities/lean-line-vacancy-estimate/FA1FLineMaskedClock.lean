import FA1FLineClockCrossing
namespace FA1FLine

def maskedRefresh (active : ℤ→Bool) (a : Ring) (x : Layout) : Layout :=
  if active a.1 then refresh a x else x

def runMasked (active : ℤ→Bool) : List Ring→Layout→Layout
  | [], x => x
  | a::l, x => runMasked active l (maskedRefresh active a x)

lemma masked_refresh_ne_has_parent (a : Ring) (x y : Layout) (M N : ℤ→Bool) (j : ℤ)
    (he : j=a.1 → M a.1=N a.1)
    (h : maskedRefresh M a x j≠maskedRefresh N a y j) :
    ∃ i, x i≠y i ∧ mayMove a i j := by
  by_cases K : j=a.1
  · unfold maskedRefresh at h
    rw [← he K] at h
    by_cases E : M a.1
    · exact refresh_ne_has_parent a x y j (by simpa [E] using h)
    · exact ⟨j,by simpa [E] using h,Or.inl rfl⟩
  · have Hx : maskedRefresh M a x j=x j := by unfold maskedRefresh; split <;> simp [refresh,K]
    have Hy : maskedRefresh N a y j=y j := by unfold maskedRefresh; split <;> simp [refresh,K]
    exact ⟨j,by simpa only [Hx,Hy] using h,Or.inl rfl⟩

lemma reaches_refl (l : List Ring) (j : ℤ) : reaches l j j := by
  induction l with
  | nil => rfl
  | cons a l ih => exact ⟨j,Or.inl rfl,ih⟩

/-- Either the suffix disagreement traces to an already exterior site, or
the two rules at its first differing update have a differing parent.
This permits arbitrary boundary-cutoff differences outside W. -/
theorem masked_coupled_line_disagreement_has_exterior_path (l : List Ring)
    (W : Set ℤ) (M N : ℤ→Bool) (x y : Layout) (j : ℤ)
    (HM : ∀ i∈W, M i=N i) (Hxy : ∀ i∈W, x i=y i)
    (H : runMasked M l x j≠runMasked N l y j) :
    ∃ i ∉ W, reaches l i j := by
  classical
  induction l generalizing W x y j with
  | nil => exact ⟨j,fun hj=>H (Hxy j hj),rfl⟩
  | cons a l ih =>
    let V : Set ℤ := {i | i∈W ∧ ∀ p, mayMove a p i → p∈W}
    have HM' : ∀ i∈V, M i=N i := fun i hi=>HM i hi.1
    have Hxy' : ∀ i∈V, maskedRefresh M a x i=maskedRefresh N a y i := by
      intro i hi
      by_contra Hn
      obtain ⟨p,hp,hmove⟩ := masked_refresh_ne_has_parent a x y M N i
        (fun he=>HM _ (he ▸ hi.1)) Hn
      exact hp (Hxy p (hi.2 _ hmove))
    obtain ⟨i,hi,HR⟩ := ih V (maskedRefresh M a x) (maskedRefresh N a y) j HM' Hxy' H
    by_cases hiW : i∈W
    · have notAll : ¬∀ p, mayMove a p i → p∈W := fun h=>hi ⟨hiW,h⟩
      push_neg at notAll
      obtain ⟨p,hmove,hp⟩ := notAll
      exact ⟨p,hp,i,hmove,HR⟩
    · exact ⟨i,hiW,i,Or.inl rfl,HR⟩

theorem masked_disagreement_two_site_sequences (l : List Ring) (x y : Layout)
    (M N : ℤ→Bool) (j : ℤ) (d : ℕ)
    (HM : ∀ i, j-(d:ℤ) < i → i < j+(d:ℤ) → M i=N i)
    (H : ∀ i, j-(d:ℤ) < i → i < j+(d:ℤ) → x i=y i)
    (hne : runMasked M l x j≠runMasked N l y j) :
    (ascendingTo j d).Sublist (l.map Prod.fst) ∨
      (descendingTo j d).Sublist (l.map Prod.fst) := by
  let W : Set ℤ := {i | j-(d:ℤ) < i ∧ i < j+(d:ℤ)}
  obtain ⟨i,HI,HR⟩ := masked_coupled_line_disagreement_has_exterior_path l W M N x y j
    (fun k hk=>HM k hk.1 hk.2) (fun k hk=>H k hk.1 hk.2) hne
  obtain ⟨s,hs,hW⟩ := reaches_clock_subsequence l i j HR
  by_cases he : i ≤ j-(d:ℤ)
  · exact Or.inl ((crosses_contains_ascending s i j hW d he).trans hs)
  · have he' : j+(d:ℤ) ≤ i := by by_contra nh; exact HI ⟨by omega,by omega⟩
    exact Or.inr ((crosses_contains_descending s i j hW d he').trans hs)

#print axioms masked_disagreement_two_site_sequences
end FA1FLine
