import FA1FLineCoupledAncestry
namespace FA1FLine
open List

def ascendingTo (j : ℤ) : ℕ→ List ℤ
  | 0 => []
  | d+1 => (j-(d:ℤ))::ascendingTo j d

def descendingTo (j : ℤ) : ℕ→ List ℤ
  | 0 => []
  | d+1 => (j+(d:ℤ))::descendingTo j d

@[simp] lemma ascendingTo_length (j : ℤ) (d : ℕ) : (ascendingTo j d).length = d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [ascendingTo,ih]

@[simp] lemma descendingTo_length (j : ℤ) (d : ℕ) : (descendingTo j d).length = d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [descendingTo,ih]

/-- In one dimension a left-to-right dependency must use the specified
chronological sites in order. Wandering and loops cost clock rings but
cannot replace any of these required sites. -/
lemma crosses_contains_ascending (s : List ℤ) (i j : ℤ) (h : crosses s i j)
    (d : ℕ) (hi : i ≤ j-(d:ℤ)) : (ascendingTo j d).Sublist s := by
  induction s generalizing i d with
  | nil =>
    change i=j at h
    have hd : d=0 := by omega
    simp [hd,ascendingTo]
  | cons k s ih =>
    rcases d with _|d
    · simp [ascendingTo]
    obtain ⟨H,HR⟩ := h
    by_cases he : k ≤ j-((d+1:ℕ):ℤ)
    · exact (ih k HR (d+1) he).cons k
    · have hk : k=j-(d:ℤ) := by rcases H with HD|HD <;> omega
      have hK : k≤j-(d:ℤ) := hk.le
      change ((j-(d:ℤ))::ascendingTo j d).Sublist (k::s)
      rw [← hk]
      exact (ih k HR d hK).cons₂ _

lemma crosses_contains_descending (s : List ℤ) (i j : ℤ) (h : crosses s i j)
    (d : ℕ) (hi : j+(d:ℤ) ≤ i) : (descendingTo j d).Sublist s := by
  induction s generalizing i d with
  | nil =>
    change i=j at h
    have hd : d=0 := by omega
    simp [hd,descendingTo]
  | cons k s ih =>
    rcases d with _|d
    · simp [descendingTo]
    obtain ⟨H,HR⟩ := h
    by_cases he : j+((d+1:ℕ):ℤ) ≤ k
    · exact (ih k HR (d+1) he).cons k
    · have hk : k=j+(d:ℤ) := by rcases H with HD|HD <;> omega
      have hK : j+(d:ℤ) ≤ k := hk.ge
      change ((j+(d:ℤ))::descendingTo j d).Sublist (k::s)
      rw [← hk]
      exact (ih k HR d hK).cons₂ _

/-- Either of two explicit, deterministic clock sequences witnesses a
possible coupling failure, regardless of the number of exterior sites. -/
theorem coupled_disagreement_forces_two_site_sequences (l : List Ring) (x y : Layout)
    (j : ℤ) (d : ℕ) (h : ∀ i, j-(d:ℤ) < i → i < j+(d:ℤ) → x i=y i)
    (hne : run l x j ≠ run l y j) :
    (ascendingTo j d).Sublist (l.map Prod.fst) ∨
      (descendingTo j d).Sublist (l.map Prod.fst) := by
  obtain ⟨i,HI,HR⟩ := coupled_line_disagreement_has_path l x y j hne
  obtain ⟨s,hs,hW⟩ := reaches_clock_subsequence l i j HR
  by_cases he : i ≤ j-(d:ℤ)
  · exact Or.inl ((crosses_contains_ascending s i j hW d he).trans hs)
  · have he' : j+(d:ℤ) ≤ i := by by_contra nh; exact HI (h i (by omega) (by omega))
    exact Or.inr ((crosses_contains_descending s i j hW d he').trans hs)

#print axioms coupled_disagreement_forces_two_site_sequences
end FA1FLine
