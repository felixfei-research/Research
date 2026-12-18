import Mathlib.Tactic

/-! The canonical start of an integer queue word of total increment -1 is the
first minimum of its prefix path before the terminal time. This formulation
compares all circular starts, including the wrapped leg. -/
namespace GWFringe

def GoodStart (n : ℕ) (P : ℕ → ℤ) (s : ℕ) : Prop :=
  s < n ∧
  (∀ t, s ≤ t → t < n → P s ≤ P t) ∧
  (∀ t, t < s → P s ≤ P t - 1)

theorem goodStart_iff_firstMinimum {n s : ℕ} {P : ℕ → ℤ} :
    GoodStart n P s ↔ s < n ∧ (∀ t < n, P s ≤ P t) ∧
      (∀ t < s, P s < P t) := by
  constructor
  · rintro ⟨hs, hafter, hbefore⟩
    refine ⟨hs, ?_, ?_⟩
    · intro t ht
      by_cases h : t < s
      · have := hbefore t h
        omega
      · exact hafter t (by omega) ht
    · intro t ht
      have := hbefore t ht
      omega
  · rintro ⟨hs, hmin, hbefore⟩
    refine ⟨hs, fun t _ ht => hmin t ht, ?_⟩
    intro t ht
    have := hbefore t ht
    omega

theorem goodStart_exists_unique {n : ℕ} (hn : 0 < n) (P : ℕ → ℤ) :
    ∃! s, GoodStart n P s := by
  have hex : ∃ s ∈ Finset.range n, ∀ t ∈ Finset.range n, P s ≤ P t := by
    apply Finset.exists_min_image
    exact ⟨0, Finset.mem_range.mpr hn⟩
  classical
  let C (s : ℕ) : Prop := s < n ∧ ∀ t < n, P s ≤ P t
  have hC : ∃ s, C s := by
    obtain ⟨s, hs, hmin⟩ := hex
    exact ⟨s, Finset.mem_range.mp hs, fun t ht => hmin t (Finset.mem_range.mpr ht)⟩
  let s := Nat.find hC
  have hs : C s := Nat.find_spec hC
  refine ⟨s, goodStart_iff_firstMinimum.mpr ⟨hs.1, hs.2, ?_⟩, ?_⟩
  · intro t ht
    have ht' : t < n := lt_trans ht hs.1
    by_contra! hn'
    have hh : C t := ⟨ht', fun u hu => hn'.trans (hs.2 u hu)⟩
    have := Nat.find_min' hC hh
    omega
  · intro t ht
    obtain ⟨ht, hmin, hfirst⟩ := goodStart_iff_firstMinimum.mp ht
    have hst : s ≤ t := Nat.find_min' hC ⟨ht, hmin⟩
    by_contra h
    have hlt : s < t := by omega
    exact (not_lt_of_ge (hs.2 t ht)) (hfirst s hlt)

#print axioms goodStart_exists_unique
end GWFringe
